"""Rigorous Arb interval certification of ALL Scale-1 and Scale-2 transfer hypotheses
of Theorem 3.1 (return-map persistence and hyperbolicity).

Run from the repository root:
    python python/transfer.py
"""

from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

Poly = dict[tuple[int, int], arb]


def _poly_add(a: Poly, b: Poly, scale: arb | None = None) -> Poly:
    out = dict(a)
    for key, val in b.items():
        term = val if scale is None else scale * val
        out[key] = out.get(key, arb(0)) + term
    return out


def _poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, arb(0)) + v1 * v2
    return out


def _poly_scale(a: Poly, s: arb) -> Poly:
    return {k: s * v for k, v in a.items()}


def _poly_pow(a: Poly, n: int) -> Poly:
    res: Poly = {(0, 0): arb(1)}
    for _ in range(n):
        res = _poly_mul(res, a)
    return res


def _poly_dx(a: Poly) -> Poly:
    return {(i - 1, j): v * i for (i, j), v in a.items() if i > 0}


def _poly_dy(a: Poly) -> Poly:
    return {(i, j - 1): v * j for (i, j), v in a.items() if j > 0}


def _poly_delta_x(a: Poly, tau: arb) -> Poly:
    # Polynomial a((1 + tau) * z1, z2) - a(z1, z2).
    return {(i, j): v * ((1 + tau) ** i - 1) for (i, j), v in a.items() if i > 0}


def _poly_bound(a: Poly, radius: arb) -> arb:
    total = arb(0)
    for (i, j), v in a.items():
        total += abs(v).upper() * (radius ** (i + j))
    return total.upper()


def _poly_grad_bound(a: Poly, radius: arb) -> arb:
    bx = _poly_bound(_poly_dx(a), radius)
    by = _poly_bound(_poly_dy(a), radius)
    return (bx * bx + by * by).sqrt().upper()


def _build_harmonics(z1: Poly, z2: Poly, c: list[arb]) -> tuple[Poly, Poly, Poly, Poly]:
    r2 = _poly_add(_poly_pow(z1, 2), _poly_pow(z2, 2))
    r4 = _poly_pow(r2, 2)
    r6 = _poly_pow(r2, 3)

    c1, s1 = z1, z2
    c2 = _poly_add(_poly_pow(z1, 2), _poly_pow(z2, 2), arb(-1))
    s2 = _poly_scale(_poly_mul(z1, z2), arb(2))
    c3 = _poly_add(_poly_mul(c2, c1), _poly_mul(s2, s1), arb(-1))
    s3 = _poly_add(_poly_mul(s2, c1), _poly_mul(c2, s1))
    c4 = _poly_add(_poly_mul(c3, c1), _poly_mul(s3, s1), arb(-1))
    s4 = _poly_add(_poly_mul(s3, c1), _poly_mul(c3, s1))
    c5 = _poly_add(_poly_mul(c4, c1), _poly_mul(s4, s1), arb(-1))
    s5 = _poly_add(_poly_mul(s4, c1), _poly_mul(c4, s1))
    c6 = _poly_add(_poly_mul(c5, c1), _poly_mul(s5, s1), arb(-1))
    s6 = _poly_add(_poly_mul(s5, c1), _poly_mul(c5, s1))

    P5: Poly = {}
    for coef, poly in (
        (c[0], _poly_mul(r4, c1)),
        (c[1], _poly_mul(r4, s1)),
        (c[2], _poly_mul(r2, c3)),
        (c[3], _poly_mul(r2, s3)),
        (c[4], c5),
        (c[5], s5),
    ):
        P5 = _poly_add(P5, poly, coef)

    P6: Poly = {}
    for coef, poly in (
        (c[6], r6),
        (c[7], _poly_mul(r4, c2)),
        (c[8], _poly_mul(r4, s2)),
        (c[9], _poly_mul(r2, c4)),
        (c[10], _poly_mul(r2, s4)),
        (c[11], c6),
        (c[12], s6),
    ):
        P6 = _poly_add(P6, poly, coef)

    B3: Poly = {}
    for coef, poly in (
        (c[13], _poly_mul(r2, c1)),
        (c[14], _poly_mul(r2, s1)),
        (c[15], c3),
        (c[16], s3),
    ):
        B3 = _poly_add(B3, poly, coef)

    B4: Poly = {}
    for coef, poly in (
        (c[17], r4),
        (c[18], _poly_mul(r2, c2)),
        (c[19], _poly_mul(r2, s2)),
        (c[20], c4),
        (c[21], s4),
    ):
        B4 = _poly_add(B4, poly, coef)

    return P5, P6, B3, B4


def _box_arb(lo: arb, hi: arb) -> arb:
    a, b = lo.lower(), hi.upper()
    mid = (a + b) / 2
    rad = max(abs(a - mid).upper(), abs(b - mid).upper())
    return mid + arb(0, rad)


def certify_scale1(
    params_s: list[str], rem_s: list[str], rd_s: str, delta: arb, eps: arb
) -> dict[str, arb]:
    ctx.prec = 1024
    p = arb(params_s[0])
    rd = arb(rd_s)
    c = [arb(s) for s in rem_s[:22]]

    # 1. Harmonic 1-norms and row-sum norm of U_r.
    assert sum(abs(x) for x in c[0:6]) < arb("0.5")
    assert sum(abs(x) for x in c[6:13]) < arb("0.1")
    assert sum(abs(x) for x in c[13:17]) < arb(4)
    assert sum(abs(x) for x in c[17:22]) < arb(2)
    assert abs(rd) < arb(1) / 4 < arb(1)
    assert 1 + abs(p) < arb(2)

    # 2. Exact bivariate polynomials P5 o U_r, P6 o U_r, B3 o U_r, B4 o U_r on |xi|_inf <= 101.
    z1: Poly = {(1, 0): rd}
    z2: Poly = {(0, 1): arb(1), (1, 0): -p}
    P5, P6, B3, B4 = _build_harmonics(z1, z2, c)

    R = arb(101)
    w_norm = (arb(2).sqrt() * R).upper()

    p5_b, gp5_b = _poly_bound(P5, R), _poly_grad_bound(P5, R)
    p6_b, gp6_b = _poly_bound(P6, R), _poly_grad_bound(P6, R)
    b3_b, gb3_b = _poly_bound(B3, R), _poly_grad_bound(B3, R)
    b4_b, gb4_b = _poly_bound(B4, R), _poly_grad_bound(B4, R)

    assert p5_b < arb("1e13") and gp5_b < arb("1e12")
    assert p6_b < arb("1e15") and gp6_b < arb("1e14")
    assert b3_b < arb("3e8") and gb3_b < arb("1e6")
    assert b4_b < arb("6e10") and gb4_b < arb("1e8")

    # 3. Verify Scale-1 perturbation bounds for both lambda = 1 and lambda = 1e-18.
    worst_alpha = arb(0)
    worst_D = arb(0)
    worst_gD = arb(0)
    for lam in (arb(1), arb(10) ** (-18)):
        a_diff = (
            (delta / (4 * lam) * b3_b + delta**2 / (5 * lam**2) * b4_b) * w_norm
            + (delta / (lam * eps)) * gp5_b
            + (delta**2 / (lam**2 * eps)) * gp6_b
        ).upper()
        d_diff = (5 * delta / (4 * lam) * b3_b + 6 * delta**2 / (5 * lam**2) * b4_b).upper()
        gd_diff = (5 * delta / (4 * lam) * gb3_b + 6 * delta**2 / (5 * lam**2) * gb4_b).upper()
        assert a_diff < arb("1e-89") < arb("1e-80")
        assert d_diff < arb("1e-210") < arb("1e-80")
        assert gd_diff < arb("1e-210") < arb("1e-80")
        if a_diff > worst_alpha:
            worst_alpha = a_diff
        if d_diff > worst_D:
            worst_D = d_diff
        if gd_diff > worst_gD:
            worst_gD = gd_diff

    # 4. Cross-check all 30 fixed-scale strips in data/centers.tsv and data/levels.tsv.
    levels = [
        line.split()
        for line in Path("data/levels.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    centers = [
        line.split()
        for line in Path("data/centers.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(levels) == 35 and len(centers) == 30
    for idx_s, fam, center_s, width_s in centers:
        idx = int(idx_s)
        a_row, b_row = levels[idx], levels[idx + 1]
        assert a_row[0] == b_row[0] == fam
        assert int(a_row[2]) == -int(b_row[2])
        e, r = Q(center_s), Q(width_s)
        factor = 10**72 if fam == "Far" else 1
        assert Q(a_row[1]) < (e - 2 * r) * factor < (e + 2 * r) * factor < Q(b_row[1])
        assert r > Q(1, 10**24)
    # Multiplier lower bound from Theorem 3.1 (|I_0'| > 1e-39, m_trav <= 2000).
    assert eps * (arb("1e-39") - arb("1e-60")) / 2000 > arb("1e-163")

    return {
        "p5": p5_b,
        "gp5": gp5_b,
        "p6": p6_b,
        "gp6": gp6_b,
        "b3": b3_b,
        "gb3": gb3_b,
        "b4": b4_b,
        "gb4": gb4_b,
        "alpha_diff": worst_alpha,
        "D_diff": worst_D,
        "gD_diff": worst_gD,
    }


def certify_scale2_collar(params_s: list[str], rem_s: list[str]) -> dict[str, arb]:
    """Rigorous interval-box cover of [0, 2*pi] x [0.99, 6.01] certifying all collar bounds."""
    ctx.prec = 128
    p, k, g, d = [arb(s) for s in params_s[:4]]
    c = [arb(s) for s in rem_s[:22]]
    h = arb(rem_s[22])
    sqd = d.sqrt()
    a_q = (p - k) / sqd
    b0_q = (a_q * a_q + g * g / d - 4) / 8

    # Collar extension margin beyond outermost strip face (r_1 - 0.01 = 1.00 vs 0.99):
    rho_c = (h * h * (arb(1) - arb("0.99") ** 2)).lower()
    assert rho_c > arb("5e-4") > arb("1e-24")
    assert 2 * arb.pi() < arb("6.29") < arb("1e6")

    n_th = 1024
    n_x = 128
    two_pi = 2 * arb.pi()
    x_lo_all = arb(99) / 100
    x_hi_all = arb(601) / 100

    # Precompute angular interval enclosures on all n_th theta sub-intervals.
    th_data = []
    for it in range(n_th):
        th = _box_arb(two_pi * it / n_th, two_pi * (it + 1) / n_th)
        s1, c1 = th.sin_cos()
        s2, c2 = (2 * th).sin_cos()
        s3, c3 = (3 * th).sin_cos()
        s4, c4 = (4 * th).sin_cos()
        s5, c5 = (5 * th).sin_cos()
        s6, c6 = (6 * th).sin_cos()
        q = 1 + b0_q * (1 - c4) - (a_q / 2) * s4
        qp = 4 * b0_q * s4 - 2 * a_q * c4
        p5 = c[0] * c1 + c[1] * s1 + c[2] * c3 + c[3] * s3 + c[4] * c5 + c[5] * s5
        p5p = -c[0] * s1 + c[1] * c1 - 3 * c[2] * s3 + 3 * c[3] * c3 - 5 * c[4] * s5 + 5 * c[5] * c5
        p6 = c[6] + c[7] * c2 + c[8] * s2 + c[9] * c4 + c[10] * s4 + c[11] * c6 + c[12] * s6
        p6p = -2 * c[7] * s2 + 2 * c[8] * c2 - 4 * c[9] * s4 + 4 * c[10] * c4 - 6 * c[11] * s6 + 6 * c[12] * c6
        th_data.append((q, qp, p5, p5p, p6, p6p))

    r_min = arb(10)
    r_max = arb(0)
    denom_min = arb(100)
    fs_max = arb(0)
    fe_max = arb(0)
    det_max = arb(0)
    dlog_max = arb(0)
    boxes_checked = 0

    for ix in range(n_x):
        x0 = x_lo_all + (x_hi_all - x_lo_all) * ix / n_x
        x1 = x_lo_all + (x_hi_all - x_lo_all) * (ix + 1) / n_x
        x_box = _box_arb(x0, x1)
        rhs_box = h * h * x_box * x_box
        rhs_lo = rhs_box.lower()
        rhs_hi = rhs_box.upper()
        rhs_mid = rhs_box.mid()

        for q, qp, p5, p5p, p6, p6p in th_data:
            qm, p5m, p6m = q.mid(), p5.mid(), p6.mid()
            # Midpoint Newton for r^4*(q - r*p5 - r^2*p6) = rhs_mid
            rm = (rhs_mid / qm).sqrt().sqrt()
            for _ in range(8):
                r2 = rm * rm
                r3 = r2 * rm
                r4 = r2 * r2
                fn = r4 * (qm - rm * p5m - r2 * p6m) - rhs_mid
                dfn = r3 * (4 * qm - 5 * rm * p5m - 6 * r2 * p6m)
                rm = (rm - fn / dfn).mid()

            # Compute conservative bracket width covering full (theta, X_*) box, with adaptive growth.
            g_at_rm = rm**4 * (q - rm * p5 - rm * rm * p6)
            dg_at_rm = (rm**3 * (4 * q - 5 * rm * p5 - 6 * rm * rm * p6)).lower()
            assert dg_at_rm > 0
            gap = max(abs(g_at_rm - rhs_lo).upper(), abs(g_at_rm - rhs_hi).upper())
            pad = (gap / dg_at_rm * arb("1.25")).upper()
            bracketed = False
            for _ in range(8):
                r_lo = (rm - pad).lower()
                r_hi = (rm + pad).upper()
                r_box = _box_arb(r_lo, r_hi)
                denom = 4 * q - 5 * r_box * p5 - 6 * r_box * r_box * p6
                g_lo = r_lo**4 * (q - r_lo * p5 - r_lo * r_lo * p6)
                g_hi = r_hi**4 * (q - r_hi * p5 - r_hi * r_hi * p6)
                if denom.lower() > arb("1.5") and g_lo.upper() < rhs_lo and g_hi.lower() > rhs_hi:
                    bracketed = True
                    break
                pad = (pad * arb("1.4")).upper()
            assert bracketed, f"Failed to bracket Scale-2 radius on box ix={ix}"

            # Strict monotonicity + IVT guarantees r(E, theta) in (r_lo, r_hi) for all (theta, X_*).
            assert r_lo > arb("0.39") and r_hi < arb("1.25")
            if r_lo < r_min:
                r_min = r_lo
            if r_hi > r_max:
                r_max = r_hi
            if denom.lower() < denom_min:
                denom_min = denom.lower()

            r_th = r_box * (-qp + r_box * p5p + r_box * r_box * p6p) / denom
            fs = (r_box * r_box + r_th * r_th).sqrt().upper()
            neg_er = r_box**3 * denom
            fe = (1 / neg_er).upper()
            det = (r_box / neg_er).upper()
            dlog = abs((8 * q - 15 * r_box * p5 - 24 * r_box * r_box * p6) / (r_box**4 * denom * denom)).upper()

            assert fs < arb(2)
            assert fe < arb(100)
            assert det < arb(10)
            assert dlog < arb(1000)

            if fs > fs_max:
                fs_max = fs
            if fe > fe_max:
                fe_max = fe
            if det > det_max:
                det_max = det
            if dlog > dlog_max:
                dlog_max = dlog
            boxes_checked += 1

    assert boxes_checked == n_th * n_x
    return {
        "boxes": arb(boxes_checked),
        "r_min": r_min,
        "r_max": r_max,
        "denom_min": denom_min,
        "fs_max": fs_max,
        "fe_max": fe_max,
        "det_max": det_max,
        "dlog_max": dlog_max,
    }


def certify_scale2_forms(
    params_s: list[str], rem_s: list[str], rd_s: str, delta: arb, eps: arb, collar: dict[str, arb]
) -> dict[str, arb]:
    ctx.prec = 1024
    p, k, g, d, u, v, b, L, N, X, Y, T, C = [arb(s) for s in params_s]
    c = [arb(s) for s in rem_s[:22]]
    h = arb(rem_s[22])
    rd = arb(rd_s)
    sqd = d.sqrt()
    tau = rd / sqd - 1

    # 1. Exact rationalization error d - r_d^2 and tau.
    d_diff = d - rd * rd
    assert arb(0) < d_diff < arb("1e-220")
    assert abs(tau) < arb(13) * arb(10) ** (-220)

    # 2. Exact polynomial representation on |z|_inf <= 1.3.
    z1: Poly = {(1, 0): arb(1)}
    z2: Poly = {(0, 1): arb(1)}
    P5, P6, B3, B4 = _build_harmonics(z1, z2, c)

    Ux: Poly = {(1, 0): 1 / sqd}
    Uy: Poly = {(0, 1): arb(1), (1, 0): p / sqd}
    H2s = _poly_add(_poly_pow(Ux, 2), _poly_pow(Uy, 2), -b)
    H3s = _poly_add(
        _poly_add(_poly_scale(_poly_pow(Ux, 3), u), _poly_mul(_poly_pow(Ux, 2), Uy), v),
        _poly_pow(Uy, 3),
    )
    D2s = _poly_add(
        _poly_add(_poly_scale(_poly_pow(Ux, 2), X), _poly_mul(Ux, Uy), Y),
        _poly_pow(Uy, 2),
        T,
    )
    LNs = _poly_add(_poly_scale(Ux, L), Uy, N)

    dP5 = _poly_delta_x(P5, tau)
    dP6 = _poly_delta_x(P6, tau)
    dB3 = _poly_delta_x(B3, tau)
    dB4 = _poly_delta_x(B4, tau)
    dP = _poly_add(dP5, dP6)

    # Exact evaluation at z = (1, 0) confirming why |alpha - alpha_0| exceeds 10^-110 pointwise!
    val_10 = sum(val for (i, j), val in dP.items() if j == 0)
    dx_10 = sum(val for (i, j), val in _poly_dx(dP).items() if j == 0)
    dy_10 = sum(val for (i, j), val in _poly_dy(dP).items() if j == 0)
    exact_diff_10 = (dx_10 * dx_10 + dy_10 * dy_10).sqrt() / eps
    exact_pot_10 = abs(val_10) / eps
    assert arb("7.0e-101") < exact_pot_10 < arb("7.2e-101")
    assert arb("5.2e-100") < exact_diff_10 < arb("5.3e-100")
    assert exact_diff_10 > arb("1e-110")

    # 3. Rigorous global bounds on |z|_inf <= 1.3.
    Rbox = arb(13) / 10
    w_norm = (arb(2).sqrt() * Rbox).upper()

    chi = _poly_add(
        dP,
        _poly_add(_poly_scale(H3s, delta), _poly_scale(H2s, delta * delta)),
    )
    grad_chi = _poly_grad_bound(chi, Rbox)
    assert grad_chi < arb("1e-215")

    nonex_scalar = _poly_add(
        _poly_add(_poly_scale(LNs, delta / 3), {(0, 0): delta * delta * C / 2}),
        _poly_add(_poly_scale(dB3, arb(1) / 4), _poly_scale(dB4, arb(1) / 5)),
    )
    alpha_nonex = ((1 / sqd) * _poly_bound(nonex_scalar, Rbox) * w_norm).upper()
    assert alpha_nonex < arb("1e-215")

    alpha_diff = (alpha_nonex + grad_chi / eps).upper()
    assert alpha_diff < arb("1e-95") < arb("1e-80")

    D_diff = _poly_scale(
        _poly_add(
            _poly_add(_poly_scale(LNs, delta), {(0, 0): delta * delta * C}),
            _poly_add(_poly_scale(dB3, arb(5) / 4), _poly_scale(dB4, arb(6) / 5)),
        ),
        1 / sqd,
    )
    D_diff_bd = _poly_bound(D_diff, Rbox)
    gD_diff_bd = _poly_grad_bound(D_diff, Rbox)
    assert D_diff_bd < arb("1e-210") < arb("1e-80")
    assert gD_diff_bd < arb("1e-210") < arb("1e-80")

    a0_scalar = _poly_add(
        _poly_add(_poly_scale(D2s, arb(1) / 4), _poly_scale(B3, arb(1) / 4)),
        _poly_scale(B4, arb(1) / 5),
    )
    alpha0_bd = ((1 / sqd) * _poly_bound(a0_scalar, Rbox) * w_norm).upper()
    alpha_bd = (alpha0_bd + alpha_diff).upper()
    assert alpha_bd < arb("1e3") < arb("1e10")

    D0 = _poly_scale(
        _poly_add(_poly_add(D2s, _poly_scale(B3, arb(5) / 4)), _poly_scale(B4, arb(6) / 5)),
        1 / sqd,
    )
    D_bd = (_poly_bound(D0, Rbox) + D_diff_bd).upper()
    gD_bd = (_poly_grad_bound(D0, Rbox) + gD_diff_bd).upper()
    assert D_bd < arb("1e3") < arb("1e8")
    assert gD_bd < arb("1e3") < arb("1e8")

    # 4a. Direct Theorem 3.1 bounds (using |alpha - alpha_0| < 1e-95 < 1e-80, no cancellation needed).
    l_gen = arb("1e6")
    b_gen = (4 * arb("1e16") * eps).upper()
    disp_direct = (l_gen * (2 * arb("1e-80") + arb("1e17") * b_gen)).upper()
    mult_direct = (l_gen * (2 * arb("1e8") * arb("1e-80") + arb("1e36") * b_gen + 2 * eps * arb("1e35"))).upper()
    assert disp_direct < arb("1e-73")
    assert mult_direct < arb("1e-60")

    # Compare against smallest certified remote face flux and hyperbolicity factor:
    face_min = (2 * arb.pi() / sqd * h * h * arb("1.0") ** 2 * arb("1.491e-48")).lower()
    hyp_min = (2 * arb.pi() / sqd * arb("6.633e-48")).lower()
    assert face_min > arb("1e-48") > disp_direct * arb("1e24")
    assert hyp_min > arb("1.7e-46") > mult_direct * arb("1e13")
    assert (eps * (hyp_min - mult_direct)).lower() > arb("1e-166") > arb("1e-171")

    # 4b. Sharpened Scale-2 bounds using exact-differential cancellation int_0^{2pi} F*(d chi) = 0.
    two_pi = (2 * arb.pi()).upper()
    fs_hi = collar["fs_max"].upper()
    fe_hi = collar["fe_max"].upper()
    det_hi = collar["det_max"].upper()
    dlog_hi = collar["dlog_max"].upper()

    A_hi = (fs_hi * alpha_bd).upper()
    B_hi = (fe_hi * alpha_bd).upper()
    assert (eps * B_hi).upper() < arb(1) / 2
    K_hi = (D_bd * det_hi).upper()
    KE_hi = (gD_bd * fe_hi * det_hi + D_bd * det_hi * dlog_hi).upper()
    b_sharp = (2 * two_pi * eps * A_hi).upper()
    assert b_sharp < arb("1e-24")

    disp_sharp = (two_pi * (fs_hi * alpha_nonex + K_hi * b_sharp)).upper()
    mult_sharp = (two_pi * (det_hi * D_diff_bd + KE_hi * b_sharp + 2 * eps * B_hi * K_hi)).upper()
    assert disp_sharp < arb("1e-110")
    assert mult_sharp < arb("1e-108")

    return {
        "d_diff": d_diff,
        "tau": abs(tau),
        "exact_pot_10": exact_pot_10,
        "exact_diff_10": exact_diff_10,
        "grad_chi": grad_chi,
        "alpha_nonex": alpha_nonex,
        "alpha_diff": alpha_diff,
        "D_diff": D_diff_bd,
        "gD_diff": gD_diff_bd,
        "alpha_bd": alpha_bd,
        "D_bd": D_bd,
        "gD_bd": gD_bd,
        "disp_direct": disp_direct,
        "mult_direct": mult_direct,
        "disp_sharp": disp_sharp,
        "mult_sharp": mult_sharp,
        "face_min": face_min,
        "hyp_min": hyp_min,
    }


def main() -> None:
    params_s = Path("data/params.txt").read_text(encoding="utf-8").split()
    rem_s = Path("data/remote_h5.txt").read_text(encoding="utf-8").split()
    rd_s = Path("data/sqrt_d_rat.txt").read_text(encoding="utf-8").strip()
    witness = dict(
        line.split()
        for line in Path("data/witness_h5.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    )
    assert witness["r_d"] == rd_s and witness["d"] == params_s[3]
    ctx.prec = 1024
    delta = arb(witness["delta"])
    eps = arb(witness["epsilon"])

    s1 = certify_scale1(params_s, rem_s, rd_s, delta, eps)
    collar = certify_scale2_collar(params_s, rem_s)
    s2 = certify_scale2_forms(params_s, rem_s, rd_s, delta, eps, collar)

    print("Scale 1 (|xi|_inf <= 101, 30 fixed-scale collars): CERTIFIED")
    print(f"  |alpha - alpha_0| <= {s1['alpha_diff'].str(6)} (< 1e-89 < 1e-80)")
    print(f"  |D - D_0|         <= {s1['D_diff'].str(6)} (< 1e-210 < 1e-80)")
    print(f"  |grad(D - D_0)|   <= {s1['gD_diff'].str(6)} (< 1e-210 < 1e-80)")
    print(
        f"Scale 2 collar ({int(float(collar['boxes']))} interval boxes on [0, 2*pi] x [0.99, 6.01]): CERTIFIED"
    )
    print(
        f"  r in [{collar['r_min'].str(6)}, {collar['r_max'].str(6)}], "
        f"min(4q-5rP5-6r^2P6) >= {collar['denom_min'].str(6)} (> 1.5)"
    )
    print(
        f"  |F_s| <= {collar['fs_max'].str(6)} (< 2), "
        f"|F_E| <= {collar['fe_max'].str(6)} (< 1e2), "
        f"|d_E log|det|| <= {collar['dlog_max'].str(6)} (< 1e3)"
    )
    print("Scale 2 forms & transfer (|z|_inf <= 1.3): CERTIFIED")
    print(
        f"  z=(1,0): |Delta(P5+P6)|/eps = {s2['exact_pot_10'].str(6)}, "
        f"|-eps^-1 d(Delta(P5+P6))| = {s2['exact_diff_10'].str(6)}"
    )
    print(f"  |grad chi|        <= {s2['grad_chi'].str(6)} (< 1e-215)")
    print(f"  |alpha_nonex|     <= {s2['alpha_nonex'].str(6)} (< 1e-215)")
    print(f"  |alpha - alpha_0| <= {s2['alpha_diff'].str(6)} (< 1e-95 < 1e-80)")
    print(f"  |D - D_0|         <= {s2['D_diff'].str(6)} (< 1e-210 < 1e-80)")
    print(f"  |grad(D - D_0)|   <= {s2['gD_diff'].str(6)} (< 1e-210 < 1e-80)")
    print(
        f"  |alpha| <= {s2['alpha_bd'].str(6)}, "
        f"|D| <= {s2['D_bd'].str(6)}, "
        f"|grad D| <= {s2['gD_bd'].str(6)} (< 1e3)"
    )
    print(
        f"  Direct Theorem 3.1: |Phi - I_0| <= {s2['disp_direct'].str(6)} (< 1e-73), "
        f"|log(M)/eps - I_0'| <= {s2['mult_direct'].str(6)} (< 1e-60)"
    )
    print(
        f"  Exact-diff sharpened: |Phi - I_0| <= {s2['disp_sharp'].str(6)} (< 1e-110), "
        f"|log(M)/eps - I_0'| <= {s2['mult_sharp'].str(6)} (< 1e-108)"
    )


if __name__ == "__main__":
    main()
