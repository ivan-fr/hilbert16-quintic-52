"""Arb validation on the remote quintic annulus. Run from the repository root."""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import sys
from flint import arb, arb_poly, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 4096
N_HALF = N // 2
ORDER = 308
L_SERIES = 2 * ORDER + 1
UNIT = 10**80


def load_inputs():
    p, k, g, d, *_, X, Y, T, C = map(arb, Path("data/params.txt").read_text(encoding="utf-8").split())
    rem = list(map(arb, Path("data/remote_h5.txt").read_text(encoding="utf-8").split()))
    assert len(rem) == 23
    h = rem[22]
    assert arb("0.16") < h < arb("0.17")
    roots = [int(x) for x in Path("data/roots_h5.txt").read_text(encoding="utf-8").split()]
    assert len(roots) == 22
    return (p, k, g, d, X, Y, T), (rem[0:6], rem[6:13], rem[13:17], rem[17:22], h), roots


def _trig_pow_table(prec: int):
    ctx.prec = prec
    dth = arb.pi() / N_HALF
    s, c = dth.sin_cos()
    tab = [(s, c)]
    for _ in range(1, 11):
        s, c = 2 * s * c, c * c - s * s
        tab.append((s, c))
    return tab


def _eval_node(idx: int, tab, base, rem_c):
    p, k, g, d, X, Y, T = base
    p5c, p6c, b3c, b4c, _ = rem_c
    inv_ds = 1 / d.sqrt()
    s1, c1 = arb(0), arb(1)
    for bit in range(11):
        if idx & (1 << bit):
            sb, cb = tab[bit]
            s1, c1 = s1 * cb + c1 * sb, c1 * cb - s1 * sb
    s2, c2 = 2 * s1 * c1, c1 * c1 - s1 * s1
    s3, c3 = s2 * c1 + c2 * s1, c2 * c1 - s2 * s1
    s4, c4 = 2 * s2 * c2, c2 * c2 - s2 * s2
    s5, c5 = s4 * c1 + c4 * s1, c4 * c1 - s4 * s1
    s6, c6 = 2 * s3 * c3, c3 * c3 - s3 * s3
    x = c1 * inv_ds
    y = s1 + p * x
    q = (s1 * (y - k * x) - d * x * x) ** 2 + (g * x * s1) ** 2
    D2 = X * x * x + Y * x * y + T * y * y
    P5 = p5c[0] * c1 + p5c[1] * s1 + p5c[2] * c3 + p5c[3] * s3 + p5c[4] * c5 + p5c[5] * s5
    P6 = (
        p6c[0]
        + p6c[1] * c2
        + p6c[2] * s2
        + p6c[3] * c4
        + p6c[4] * s4
        + p6c[5] * c6
        + p6c[6] * s6
    )
    B3 = b3c[0] * c1 + b3c[1] * s1 + b3c[2] * c3 + b3c[3] * s3
    B4 = b4c[0] + b4c[1] * c2 + b4c[2] * s2 + b4c[3] * c4 + b4c[4] * s4
    return q, D2, P5, P6, B3, B4


def _series_chunk(args: tuple[int, int, int]) -> list[tuple[str, str]]:
    i0, i1, prec = args
    ctx.prec = prec
    base, rem_c, _ = load_inputs()
    tab = _trig_pow_table(prec)
    sums = [arb(0) for _ in range(ORDER + 1)]
    one_p = arb_poly([1])
    two_p = arb_poly([2])
    four_p = arb_poly([4])

    for idx in range(i0, i1):
        q, D2, P5, P6, B3, B4 = _eval_node(idx, tab, base, rem_c)
        iq = 1 / q
        r0 = iq.sqrt().sqrt()
        a = P5 * iq * r0
        b = P6 * iq * r0 * r0

        # Rigorous arb_poly Newton iteration solving w^4*(1 - a*t*w - b*t^2*w^2) = 1.
        w = one_p
        v = arb_poly([arb(1) / 4])
        m = 1
        while m < L_SERIES:
            m2 = min(2 * m, L_SERIES)
            dm = m2 - m
            w2 = (w * w).truncate(m2)
            w4 = (w2 * w2).truncate(m2)
            u = one_p - (w.left_shift(1) * a).truncate(m2) - (w2.left_shift(2) * b).truncate(m2)
            F_hi = ((w4 * u).truncate(m2) - one_p).right_shift(m)
            if m > 1:
                w_m = w.truncate(dm)
                w2_m = w2.truncate(dm)
                w3_m = (w2_m * w_m).truncate(dm)
                u_p = (
                    four_p
                    - (w_m.left_shift(1) * (5 * a)).truncate(dm)
                    - (w2_m.left_shift(2) * (6 * b)).truncate(dm)
                )
                Fp_m = (w3_m * u_p).truncate(dm)
                v = (v * (two_p - (Fp_m * v).truncate(dm))).truncate(dm)
            delta = (F_hi * v).truncate(dm).left_shift(m)
            w = w - delta
            m = m2

        w2 = (w * w).truncate(L_SERIES)
        w4 = (w2 * w2).truncate(L_SERIES)
        w5 = (w4 * w).truncate(L_SERIES)
        w6 = (w4 * w2).truncate(L_SERIES)

        c_d2 = D2 * iq / 4
        c_b3 = B3 * iq * r0 / 4
        c_b4 = B4 * iq * r0 * r0 / 5

        sums[0] += c_d2 * w4[0]
        for j in range(1, ORDER + 1):
            sums[j] += c_d2 * w4[2 * j] + c_b3 * w5[2 * j - 1] + c_b4 * w6[2 * j - 2]

    # Serialize exact ball (mid, rad) strings for deterministic IPC aggregation.
    return [(s.mid().str(180), s.rad().str(20)) for s in sums]


def coefficients(prec: int = 512) -> list[int]:
    ctx.prec = prec
    _, rem_c, _ = load_inputs()
    h = rem_c[4]
    workers = min(4, os.cpu_count() or 1)
    chunk = N_HALF // workers
    tasks = [
        (t * chunk, N_HALF if t + 1 == workers else (t + 1) * chunk, prec)
        for t in range(workers)
    ]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_series_chunk, tasks))
    else:
        parts = [_series_chunk(tasks[0])]

    sums = [arb(0) for _ in range(ORDER + 1)]
    for part in parts:
        for j, (mid_s, rad_s) in enumerate(part):
            sums[j] += arb(mid_s, rad_s)

    table: list[int] = []
    hs = 16 * h
    hs_pow = arb(1)
    for j, z in enumerate(sums):
        scaled = (z / N_HALF) * hs_pow * UNIT
        b = int(scaled.mid().floor().unique_fmpz())
        assert b < scaled < b + 1, f"Width exceeded 1 ULP at m={j}: {scaled}"
        table.append(b)
        hs_pow *= hs
    return table


def intervals(table: list[int]) -> None:
    assert len(table) == ORDER + 1
    _, rem_c, roots = load_inputs()
    h = rem_c[4]
    # Exact analytic strip & Cauchy disk inequalities (X_disk = 1.27^2 / h > 9.72, X_eval = 6.05, M_int <= 23).
    assert arb("1.27") ** 2 / h > arb("9.72")
    assert 7**102 - 1 > 46 * 10**82
    assert 23 * (605**309) * 972 * (10**61) < (972**309) * (972 - 605)
    assert 20 * 23 * (605**309) * 972 * (10**59) < (972**309) * (972 - 605)

    # Exact finite remainder bounds for m = 85..308 on y = X_*/16 <= 3/8 (matching Slope.lean).
    rem_val = sum(max(abs(a), abs(a + 1)) * (3**m) * (8 ** (ORDER - m)) for m, a in enumerate(table) if m >= 85)
    rem_der = sum(m * max(abs(a), abs(a + 1)) * (3 ** (m - 1)) * (8 ** (ORDER + 1 - m)) for m, a in enumerate(table) if m >= 85)
    assert rem_val * (10**64) < UNIT * (8**ORDER)
    assert rem_der * (10**63) < 16 * UNIT * (8**ORDER)

    err_val = arb(0, "1e-58")
    err_der = arb(0, "1e-57")
    r_hw = arb("0.01")
    ball = arb(0, r_hw)
    head = table[:85]

    for idx, rn in enumerate(roots):
        center = arb(rn) / 100
        a: list[arb] = []
        for n in reversed(head):
            c = arb(2 * n + 1, 1) / (2 * UNIT)
            a = [c] + [v / 16 for v in a]
            for i in range(len(a) - 1):
                a[i] += center * a[i + 1]

        def value(y: arb) -> arb:
            z = arb(0)
            for coef in reversed(a):
                z = coef + y * z
            return z + err_val

        grad = arb(0)
        for i in range(len(head) - 1, 0, -1):
            grad = i * a[i] + ball * grad
        grad += err_der
        sigma = -1 if (idx + 1) % 2 == 1 else 1
        slope_ball = sigma * grad
        assert slope_ball > arb("1e-48"), f"Slope failed on strip {idx + 1}"
        # Since center + ball >= center - r_hw > 0 and sigma * grad >= slope_ball.lower() > 0:
        hyp_lo = (center - r_hw) * slope_ball.lower() / 2 - abs(value(ball)).upper()
        assert hyp_lo > arb("1e-48"), f"Hyperbolicity failed on strip {idx + 1}: {hyp_lo}"
        assert min(sigma * value(r_hw), -sigma * value(-r_hw)) > arb("1e-49"), (
            f"Face failed on strip {idx + 1}"
        )


def _faces_worker(face_indices: list[tuple[int, int, int]]) -> list[tuple[int, int, str, str]]:
    ctx.prec = 4096
    base, rem_c, _ = load_inputs()
    h = rem_c[4]
    tab = _trig_pow_table(4096)
    nodes = [_eval_node(idx, tab, base, rem_c) for idx in range(N_HALF)]
    # Precompute 512-bit midpoints for fast Newton warm-start.
    ctx.prec = 512
    nodes512 = [(arb(q.mid()), arb(P5.mid()), arb(P6.mid())) for q, _, P5, P6, _, _ in nodes]
    h512 = arb(h.mid())

    ctx.prec = 4096
    tol = arb(0, "1e-85")
    rad_eps = arb("1e-220")
    out: list[tuple[int, int, str, str]] = []

    for sidx, rn, side in face_indices:
        x_star = arb(rn + side) / 100
        t = (h * x_star).sqrt()
        t2 = t * t
        t_mid = t.mid()
        t2_mid = t2.mid()

        ctx.prec = 512
        t5 = (h512 * arb(rn + side) / 100).sqrt()
        t5_2 = t5 * t5
        ctx.prec = 4096

        flux = arb(0)
        deriv = arb(0)
        for (q, D2, P5, P6, B3, B4), (q5, p5_5, p6_5) in zip(nodes, nodes512, strict=True):
            qm, p6m = q.mid(), P6.mid()
            for sgn in (1, -1):
                P5s = P5 if sgn == 1 else -P5
                B3s = B3 if sgn == 1 else -B3
                p5s5 = p5_5 if sgn == 1 else -p5_5

                # Warm-start midpoint Newton at 512-bit, then 1 polish step at 4096-bit.
                ctx.prec = 512
                x5 = q5.sqrt().sqrt().inv() if hasattr(q5, "inv") else 1 / q5.sqrt().sqrt()
                for _ in range(7):
                    x5_2 = x5 * x5
                    x5_3 = x5_2 * x5
                    x5_4 = x5_2 * x5_2
                    fn = x5_4 * (q5 - t5 * x5 * p5s5 - t5_2 * x5_2 * p6_5) - 1
                    dfn = x5_3 * (4 * q5 - 5 * t5 * x5 * p5s5 - 6 * t5_2 * x5_2 * p6_5)
                    x5 = (x5 - fn / dfn).mid()

                ctx.prec = 4096
                x = arb(x5)
                p5m = P5s.mid()
                x2 = x * x
                x3 = x2 * x
                x4 = x2 * x2
                fn = x4 * (qm - t_mid * x * p5m - t2_mid * x2 * p6m) - 1
                dfn = x3 * (4 * qm - 5 * t_mid * x * p5m - 6 * t2_mid * x2 * p6m)
                x = (x - fn / dfn).mid()

                r = x + arb(0, rad_eps)
                lo, hi = r.lower(), r.upper()
                assert lo > 0 and hi < arb("1.8")
                denom = 4 * q - 5 * t * P5s * r - 6 * t2 * P6 * r * r
                assert denom > 0
                assert (
                    lo**4 * (q - t * P5s * lo - t2 * P6 * lo * lo)
                    < 1
                    < hi**4 * (q - t * P5s * hi - t2 * P6 * hi * hi)
                )
                r2 = r * r
                r4 = r2 * r2
                tr = t * r
                t2r2 = tr * tr
                flux += r4 * (D2 / 4 + tr * B3s / 4 + t2r2 * B4 / 5)
                deriv += (D2 + arb(5) / 4 * tr * B3s + arb(6) / 5 * t2r2 * B4) / denom

        f_val = flux / N + tol
        d_val = deriv / N + tol
        sigma = -1 if (sidx + 1) % 2 == 1 else 1
        assert side * sigma * f_val > arb("1e-49"), f"Face ({sidx + 1}, {side}) failed: {f_val}"
        assert sigma * d_val > arb("1e-48"), f"Deriv ({sidx + 1}, {side}) failed: {d_val}"
        out.append((sidx + 1, side, f_val.str(12), d_val.str(12)))
    return out


def faces() -> None:
    _, _, roots = load_inputs()
    all_faces = [(idx, rn, side) for idx, rn in enumerate(roots) for side in (-1, 1)]
    workers = min(4, os.cpu_count() or 1)
    buckets = [all_faces[w::workers] for w in range(workers)]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_faces_worker, buckets))
    else:
        parts = [_faces_worker(all_faces)]
    results = sorted((row for part in parts for row in part), key=lambda r: (r[0], r[1]))
    assert len(results) == 44
    for strip_id, side, f_str, d_str in results:
        print(strip_id, side, f_str, d_str, flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--faces"]:
        faces()
    else:
        ctx.prec = 512
        table = coefficients()
        intervals(table)
        for i, b in enumerate(table):
            print(i, b, b + 1, sep="\t")
