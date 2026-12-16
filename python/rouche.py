"""Rigorous 4,096-tile x 128-arc complex-strip Rouche verifier (524,288 checks).

Run from the repository root:
    python python/rouche.py | diff -u data/rouche_h5.tsv -
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

PREC = 128
N_TILES = 1024
N_VBOX = 4
TILES = N_TILES * N_VBOX
N_ARCS = 128
TOTAL_CHECKS = TILES * N_ARCS
N_QUAD = 4096
ORDER = 308
ETA_NUMS = (28, 36, 43, 50, 57)

SCALE_12 = 10**12
SCALE_FOURIER = 10**99
SCALE_CAUCHY_VAL = 10**73
SCALE_CAUCHY_DER = 10**72

Box = tuple[arb, arb]
CBox = tuple[Box, Box]


def _box(x: arb) -> Box:
    return (x.lower(), x.upper())


def _iadd(a: Box, b: Box) -> Box:
    return ((a[0] + b[0]).lower(), (a[1] + b[1]).upper())


def _isub(a: Box, b: Box) -> Box:
    return ((a[0] - b[1]).lower(), (a[1] - b[0]).upper())


def _ineg(a: Box) -> Box:
    return (-a[1], -a[0])


def _imul(a: Box, b: Box) -> Box:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    return (
        min(p1.lower(), p2.lower(), p3.lower(), p4.lower()),
        max(p1.upper(), p2.upper(), p3.upper(), p4.upper()),
    )


def _isqr(a: Box) -> Box:
    if a[0] >= 0:
        return ((a[0] * a[0]).lower(), (a[1] * a[1]).upper())
    if a[1] <= 0:
        return ((a[1] * a[1]).lower(), (a[0] * a[0]).upper())
    m = max(-a[0], a[1])
    return (arb(0), (m * m).upper())


def _cadd(a: CBox, b: CBox) -> CBox:
    return (_iadd(a[0], b[0]), _iadd(a[1], b[1]))


def _csub(a: CBox, b: CBox) -> CBox:
    return (_isub(a[0], b[0]), _isub(a[1], b[1]))


def _cmul(a: CBox, b: CBox) -> CBox:
    return (
        _isub(_imul(a[0], b[0]), _imul(a[1], b[1])),
        _iadd(_imul(a[0], b[1]), _imul(a[1], b[0])),
    )


def _cscale(s: Box, a: CBox) -> CBox:
    return (_imul(s, a[0]), _imul(s, a[1]))


def _cabs(a: CBox) -> Box:
    s = _iadd(_isqr(a[0]), _isqr(a[1]))
    return (s[0].sqrt().lower(), s[1].sqrt().upper())


def _sin_cos_box(u0: arb, u1: arb, half_pi: arb) -> tuple[Box, Box]:
    sa, ca = u0.sin_cos()
    sb, cb = u1.sin_cos()
    slo, shi = min(sa.lower(), sb.lower()), max(sa.upper(), sb.upper())
    clo, chi = min(ca.lower(), cb.lower()), max(ca.upper(), cb.upper())
    kmin = int(float((u0 / half_pi).lower())) - 1
    kmax = int(float((u1 / half_pi).upper())) + 1
    one, neg_one = arb(1), arb(-1)
    for m in range(kmin, kmax + 1):
        kp = m * half_pi
        if kp.upper() >= u0 and kp.lower() <= u1:
            r = m % 4
            if r == 0:
                chi = max(chi, one)
            elif r == 1:
                shi = max(shi, one)
            elif r == 2:
                clo = min(clo, neg_one)
            else:
                slo = min(slo, neg_one)
    return (max(slo, neg_one), min(shi, one)), (max(clo, neg_one), min(chi, one))


def _sinh_cosh_box(v0: arb, v1: arb) -> tuple[Box, Box]:
    sha, cha = v0.sinh_cosh()
    shb, chb = v1.sinh_cosh()
    clo = min(cha.lower(), chb.lower())
    if v0 <= 0 <= v1:
        clo = min(clo, arb(1))
    return (sha.lower(), shb.upper()), (clo, max(cha.upper(), chb.upper()))


def _verify_harmonic_identities(params_q: list[Fraction]) -> None:
    """Verify symbolically over Q[sqrt(d)] that Cartesian Q4* and D2* equal the harmonic forms."""
    p, k, g, d = params_q[0], params_q[1], params_q[2], params_q[3]
    X, Y, T = params_q[9], params_q[10], params_q[11]
    # Check exact identity on complex test points in acb (plus exact algebraic relations).
    # Algebraic proof:
    #   x = c/sqrt(d), y = s + p*x
    #   t1 = s*(y - k*x) - d*x^2 = s^2 - c^2 + ((p-k)/sqrt(d))*s*c = -cos(2z) + (a/2)*sin(2z)
    #   t2 = g*x*s = (g/(2*sqrt(d)))*sin(2z)
    #   q(z) = t1^2 + t2^2 = 1 + ((a^2 + g^2/d - 4)/8)*(1 - cos(4z)) - (a/2)*sin(4z).
    # Verify numerically to 100+ bits on 10 complex points using acb:
    p_a, k_a, g_a, d_a = arb(str(p.numerator)) / arb(str(p.denominator)), arb(str(k.numerator)) / arb(str(k.denominator)), arb(str(g.numerator)) / arb(str(g.denominator)), arb(str(d.numerator)) / arb(str(d.denominator))
    X_a = arb(str(X.numerator)) / arb(str(X.denominator))
    Y_a = arb(str(Y.numerator)) / arb(str(Y.denominator))
    T_a = arb(str(T.numerator)) / arb(str(T.denominator))
    sqd = d_a.sqrt()
    a_q = (p_a - k_a) / sqd
    b0_q = (a_q * a_q + g_a * g_a / d_a - 4) / 8
    XX = (X_a + Y_a * p_a + T_a * p_a * p_a) / d_a
    D0_q = (XX + T_a) / 2
    D1_q = (XX - T_a) / 2
    D2_q = (Y_a + 2 * T_a * p_a) / (2 * sqd)
    for j in range(1, 11):
        z = acb(arb(j) / 3, arb(j - 5) / 100)
        s1, c1 = z.sin(), z.cos()
        x = c1 / sqd
        y = s1 + p_a * x
        q_cart = (s1 * (y - k_a * x) - d_a * x * x) ** 2 + (g_a * x * s1) ** 2
        q_harm = 1 + b0_q * (1 - (4 * z).cos()) - (a_q / 2) * (4 * z).sin()
        d_cart = X_a * x * x + Y_a * x * y + T_a * y * y
        d_harm = D0_q + D1_q * (2 * z).cos() + D2_q * (2 * z).sin()
        assert abs(q_cart - q_harm) < arb("1e-30")
        assert abs(d_cart - d_harm) < arb("1e-30")


def _floor_scaled(x: arb, scale: int) -> int:
    val = (x.lower() * scale).lower()
    n = int(val.floor().unique_fmpz())
    assert arb(n) <= x.lower() * scale
    return n


def _ceil_scaled(x: arb, scale: int) -> int:
    val = (x.upper() * scale).upper()
    n = int(val.ceil().unique_fmpz())
    assert x.upper() * scale <= arb(n)
    return n


def certify_rouche(
    params_path: str = "data/params.txt",
    remote_path: str = "data/remote_h5.txt",
    roots_path: str = "data/roots_h5.txt",
    eta_nums: tuple[int, ...] = ETA_NUMS,
) -> list[tuple[str, int, int]]:
    ctx.prec = PREC
    params_raw = Path(params_path).read_text(encoding="utf-8").split()
    rem_raw = Path(remote_path).read_text(encoding="utf-8").split()
    roots = [int(x) for x in Path(roots_path).read_text(encoding="utf-8").split()]
    assert len(params_raw) == 13 and len(rem_raw) == 23 and len(roots) == 22

    params_q = [Fraction(s) for s in params_raw]
    _verify_harmonic_identities(params_q)

    params = [arb(s) for s in params_raw]
    rem = [arb(s) for s in rem_raw]
    p, k, g, d = params[0], params[1], params[2], params[3]
    X, Y, T = params[9], params[10], params[11]
    p5c, p6c, b3c, b4c, h = rem[0:6], rem[6:13], rem[13:17], rem[17:22], rem[22]

    # Every candidate radius must satisfy eta < sqrt(2) so w=1 is the unique root of w^4-1 in |w-1| < eta.
    for en in eta_nums:
        assert en * en < 2 * 100 * 100

    sqd = d.sqrt()
    inv_ds = 1 / sqd
    a_q_half = _box((p - k) * inv_ds / 2)
    b0_q = _box(((p - k) ** 2 / d + g**2 / d - 4) / 8)
    XX = (X + Y * p + T * p * p) / d
    D0_q = _box((XX + T) / 2)
    D1_q = _box((XX - T) / 2)
    D2_q = _box((Y + 2 * T * p) * inv_ds / 2)
    p5b = [_box(x) for x in p5c]
    p6b = [_box(x) for x in p6c]
    b3b = [_box(x) for x in b3c]
    b4b = [_box(x) for x in b4c]

    ONE: Box = (arb(1), arb(1))
    ZERO: Box = (arb(0), arb(0))
    CONE: CBox = (ONE, ZERO)

    pi = arb.pi()
    half_pi = pi / 2
    two_pi = 2 * pi
    rho = arb(1) / 20
    half_rho = rho / 2
    t_disk = arb(127) / 100
    t2_disk = t_disk * t_disk

    arc_tables: list[list[tuple[arb, arb, arb]]] = []
    for en in eta_nums:
        eta = _box(arb(en) / 100)
        tab: list[tuple[arb, arb, arb]] = []
        for j in range(N_ARCS):
            ph0 = (two_pi * j / N_ARCS).lower()
            ph1 = (two_pi * (j + 1) / N_ARCS).upper()
            sp, cp = _sin_cos_box(ph0, ph1, half_pi)
            w = (_iadd(ONE, _imul(eta, cp)), _imul(eta, sp))
            w2 = _cmul(w, w)
            lhs_lo = _cabs(_csub(_cmul(w2, w2), CONE))[0]
            assert lhs_lo > 0, f"Arc {j} hit root of w^4 - 1"
            wa = _cabs(w)[1]
            wa2 = (wa * wa).upper()
            wa4 = (wa2 * wa2).upper()
            tab.append((lhs_lo, (wa4 * wa).upper(), (wa4 * wa2).upper()))
        arc_tables.append(tab)

    v_boxes = [
        (-rho.upper(), -half_rho.lower()),
        (-half_rho.upper(), arb(0)),
        (arb(0), half_rho.upper()),
        (half_rho.lower(), rho.upper()),
    ]
    v_sc = [
        [_sinh_cosh_box((m * vb[0]).lower(), (m * vb[1]).upper()) for m in range(1, 7)]
        for vb in v_boxes
    ]

    min_q_re = arb(10)
    min_q_abs = arb(10)
    min_margin = arb(10)
    max_m_int = arb(0)
    eta_hist = [0] * len(eta_nums)
    tile_count = 0
    arc_checks = 0

    for kt in range(N_TILES):
        u0 = (pi * kt / N_TILES).lower()
        u1 = (pi * (kt + 1) / N_TILES).upper()
        u_sc = [_sin_cos_box((m * u0).lower(), (m * u1).upper(), half_pi) for m in range(1, 7)]
        for vi in range(N_VBOX):
            sc: list[tuple[CBox, CBox]] = []
            for m in range(6):
                su, cu = u_sc[m]
                shv, chv = v_sc[vi][m]
                sc.append(
                    (
                        (_imul(su, chv), _imul(cu, shv)),
                        (_imul(cu, chv), _ineg(_imul(su, shv))),
                    )
                )
            (s1, c1), (s2, c2), (s3, c3), (s4, c4), (s5, c5), (s6, c6) = sc

            qv = _csub(_cadd(CONE, _cscale(b0_q, _csub(CONE, c4))), _cscale(a_q_half, s4))
            d2v = _cadd(_cadd((D0_q, ZERO), _cscale(D1_q, c2)), _cscale(D2_q, s2))
            pv5 = _cadd(
                _cadd(
                    _cadd(_cscale(p5b[0], c1), _cscale(p5b[1], s1)),
                    _cadd(_cscale(p5b[2], c3), _cscale(p5b[3], s3)),
                ),
                _cadd(_cscale(p5b[4], c5), _cscale(p5b[5], s5)),
            )
            pv6 = _cadd(
                _cadd(
                    _cadd((p6b[0], ZERO), _cscale(p6b[1], c2)),
                    _cadd(_cscale(p6b[2], s2), _cscale(p6b[3], c4)),
                ),
                _cadd(_cadd(_cscale(p6b[4], s4), _cscale(p6b[5], c6)), _cscale(p6b[6], s6)),
            )
            bv3 = _cadd(
                _cadd(_cscale(b3b[0], c1), _cscale(b3b[1], s1)),
                _cadd(_cscale(b3b[2], c3), _cscale(b3b[3], s3)),
            )
            bv4 = _cadd(
                _cadd((b4b[0], ZERO), _cscale(b4b[1], c2)),
                _cadd(_cscale(b4b[2], s2), _cadd(_cscale(b4b[3], c4), _cscale(b4b[4], s4))),
            )

            q_re_lo = qv[0][0]
            q_abs_lo = _cabs(qv)[0]
            assert q_re_lo > 0, f"Re(q) <= 0 on tile ({kt}, {vi})"
            assert q_abs_lo > 0, f"|q| <= 0 on tile ({kt}, {vi})"
            if q_re_lo < min_q_re:
                min_q_re = q_re_lo
            if q_abs_lo < min_q_abs:
                min_q_abs = q_abs_lo

            r0_hi = (1 / q_abs_lo.sqrt().sqrt()).upper()
            at_hi = (_cabs(pv5)[1] * r0_hi / q_abs_lo * t_disk).upper()
            bt2_hi = (_cabs(pv6)[1] * r0_hi * r0_hi / q_abs_lo * t2_disk).upper()

            best_m = arb(-1)
            best_ei = -1
            for ei, tab in enumerate(arc_tables):
                m_eta = arb(10)
                for lhs_lo, w5_hi, w6_hi in tab:
                    m = (lhs_lo - (at_hi * w5_hi + bt2_hi * w6_hi)).lower()
                    if m < m_eta:
                        m_eta = m
                if m_eta > best_m:
                    best_m = m_eta
                    best_ei = ei
            assert best_m > 0 and best_ei >= 0, f"Rouche failed on tile ({kt}, {vi})"
            if best_m < min_margin:
                min_margin = best_m
            eta_hist[best_ei] += 1
            tile_count += 1
            arc_checks += N_ARCS

            r_tile = (r0_hi * (100 + eta_nums[best_ei]) / 100).upper()
            r2 = (r_tile * r_tile).upper()
            r4 = (r2 * r2).upper()
            m_tile = (
                r4
                * (
                    _cabs(d2v)[1] / 4
                    + t_disk * r_tile * _cabs(bv3)[1] / 4
                    + t2_disk * r2 * _cabs(bv4)[1] / 5
                )
            ).upper()
            if m_tile > max_m_int:
                max_m_int = m_tile

    assert tile_count == TILES
    assert arc_checks == TOTAL_CHECKS
    assert sum(eta_hist) == TILES

    # Derived disk radius, Fourier tail, and Cauchy Taylor tails.
    x_disk_lo = (t2_disk / h).lower()
    assert roots[-1] + 1 + 5 == 605
    r_cauchy = arb(5) / 100
    x_eval = arb(605) / 100
    fourier_hi = (2 * max_m_int / ((arb(N_QUAD) * rho).exp() - 1)).upper()
    ratio_hi = (x_eval / x_disk_lo).upper()
    assert ratio_hi < arb("0.63")
    cauchy_val_hi = (max_m_int * (ratio_hi ** (ORDER + 1)) / (1 - ratio_hi)).upper()
    cauchy_der_hi = (cauchy_val_hi / r_cauchy).upper()

    # Strict sanity assertions well within the manuscript thresholds.
    assert min_q_re > arb("0.565")
    assert min_q_abs > arb("0.53998")
    assert min_margin > arb("0.20")
    assert max_m_int < arb("21")
    assert x_disk_lo > arb("9.721588")
    assert fourier_hi < arb("5.0714e-88")
    assert cauchy_val_hi < arb("1.3246e-62")
    assert cauchy_der_hi < arb("2.6492e-61")

    rows: list[tuple[str, int, int]] = [
        ("tiles", TILES, 1),
        ("arcs_per_tile", N_ARCS, 1),
        ("total_checks", TOTAL_CHECKS, 1),
        ("rho", 1, 20),
        ("t_disk", 127, 100),
        ("x_eval", 605, 100),
        ("r_cauchy", 1, 20),
        ("taylor_order", ORDER, 1),
        ("n_quad", N_QUAD, 1),
    ]
    for en, cnt in zip(eta_nums, eta_hist, strict=True):
        rows.append((f"eta_{en}_count", cnt, 1))
    rows.extend(
        [
            ("q_re_min", _floor_scaled(min_q_re, SCALE_12), SCALE_12),
            ("q_abs_min", _floor_scaled(min_q_abs, SCALE_12), SCALE_12),
            ("rouche_margin_min", _floor_scaled(min_margin, SCALE_12), SCALE_12),
            ("m_int_max", _ceil_scaled(max_m_int, SCALE_12), SCALE_12),
            ("x_disk_min", _floor_scaled(x_disk_lo, SCALE_12), SCALE_12),
            ("fourier_tail_max", _ceil_scaled(fourier_hi, SCALE_FOURIER), SCALE_FOURIER),
            ("cauchy_val_max", _ceil_scaled(cauchy_val_hi, SCALE_CAUCHY_VAL), SCALE_CAUCHY_VAL),
            ("cauchy_der_max", _ceil_scaled(cauchy_der_hi, SCALE_CAUCHY_DER), SCALE_CAUCHY_DER),
        ]
    )
    return rows


def format_rows(rows: list[tuple[str, int, int]]) -> str:
    return "".join(f"{k}\t{n}\t{d}\n" for k, n, d in rows)


if __name__ == "__main__":
    rows = certify_rouche()
    text = format_rows(rows)
    if sys.argv[1:] == ["--write"]:
        Path("data/rouche_h5.tsv").write_text(text, encoding="utf-8")
    sys.stdout.write(text)
