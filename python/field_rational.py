"""Exact verification of the purely rational quintic witness over QQ[x, y]."""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

Poly = dict[tuple[int, int], Q]


def rows(name: str) -> list[list[str]]:
    return [
        line.split()
        for line in Path("data", name).read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def padd(a: Poly, b: Poly, scale: Q | int = 1) -> Poly:
    s = Q(scale)
    out: defaultdict[tuple[int, int], Q] = defaultdict(Q, a)
    for key, val in b.items():
        out[key] += s * val
        if out[key] == 0:
            del out[key]
    return dict(out)


def pmul(a: Poly, b: Poly) -> Poly:
    out: defaultdict[tuple[int, int], Q] = defaultdict(Q)
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            out[(i1 + i2, j1 + j2)] += v1 * v2
    return {key: val for key, val in out.items() if val != 0}


def pscale(a: Poly, c: Q | int) -> Poly:
    s = Q(c)
    return {} if s == 0 else {key: val * s for key, val in a.items()}


def ppow(a: Poly, n: int) -> Poly:
    res: Poly = {(0, 0): Q(1)}
    base = a
    exp = n
    while exp > 0:
        if exp & 1:
            res = pmul(res, base)
        base = pmul(base, base)
        exp >>= 1
    return res


def pdx(a: Poly) -> Poly:
    return {(i - 1, j): val * i for (i, j), val in a.items() if i > 0}


def pdy(a: Poly) -> Poly:
    return {(i, j - 1): val * j for (i, j), val in a.items() if j > 0}


def phomog(a: Poly, deg: int) -> Poly:
    return {k: v for k, v in a.items() if k[0] + k[1] == deg}


def read_rational_field(table: list[list[str]]) -> tuple[Poly, Poly]:
    data_rows = [r for r in table if not r[0].startswith("#")]
    terms: dict[tuple[int, int, int], Q] = {}
    for comp_s, i_s, j_s, num_s, den_s in data_rows:
        comp, i, j = int(comp_s), int(i_s), int(j_s)
        idx = (comp, i, j)
        assert idx not in terms and comp in (0, 1)
        assert i >= 0 and j >= 0 and 1 <= i + j <= 5
        val = Q(int(num_s), int(den_s))
        assert val != 0
        terms[idx] = val
    assert len(terms) == 40
    assert sum(1 for (_, i, j) in terms if i + j == 5) == 12
    dx = {(i, j): val for (c, i, j), val in terms.items() if c == 0}
    dy = {(i, j): val for (c, i, j), val in terms.items() if c == 1}
    assert len(dx) == 20 and len(dy) == 20
    return dx, dy


def check_rational(field_pair: tuple[Poly, Poly], r_str: str | None = None) -> None:
    p, k, g, d, u, v, b, L, N, X, Y, T, C = [Q(t) for t, in rows("params.txt")]
    remote = [Q(t) for t, in rows("remote_h5.txt")]
    assert len(remote) == 23
    witness = dict(rows("witness_h5.tsv"))
    delta, eta, eps, root2 = (Q(witness[k_]) for k_ in ("delta", "eta", "epsilon", "d"))
    assert (delta, eta, eps, root2) == (Q(1, 10**240), 0, Q(1, 10**120), d)

    sqrt_d_file = Path("data/sqrt_d_rat.txt").read_text(encoding="utf-8").strip()
    assert witness["r_d"] == sqrt_d_file
    if r_str is None:
        r_str = sqrt_d_file
    r_d = Q(r_str)
    # Certify 1/5 < r_d < 1/4 < 1 and 0 < d - r_d^2 < 10^-220.
    assert Q(1, 5) < r_d < Q(1, 4)
    assert Q(4, 100) < d < 1
    assert 0 < d - r_d * r_d < Q(1, 10**220)

    # Exact bivariate reconstruction over Q[x, y] using U_r(x, y) = (r_d x, y - p x).
    px: Poly = {(1, 0): Q(1)}
    py: Poly = {(0, 1): Q(1)}
    one: Poly = {(0, 0): Q(1)}
    z1 = pscale(px, r_d)
    z2 = padd(py, px, -p)
    t1 = ppow(z1, 2)
    t2 = ppow(z2, 2)
    ell = padd(t1, t2)
    c2 = padd(t1, t2, -1)
    s2 = pscale(pmul(z1, z2), 2)
    c3 = pmul(z1, padd(t1, t2, -3))
    s3 = pmul(z2, padd(pscale(t1, 3), t2, -1))
    c4 = padd(padd(ppow(t1, 2), pmul(t1, t2), -6), ppow(t2, 2))
    s4 = pscale(pmul(pmul(z1, z2), c2), 4)
    c5 = pmul(z1, padd(padd(ppow(t1, 2), pmul(t1, t2), -10), ppow(t2, 2), 5))
    s5 = pmul(z2, padd(padd(pscale(ppow(t1, 2), 5), pmul(t1, t2), -10), ppow(t2, 2)))
    c6 = padd(
        padd(padd(ppow(t1, 3), pmul(ppow(t1, 2), t2), -15), pmul(t1, ppow(t2, 2)), 15),
        ppow(t2, 3),
        -1,
    )
    s6 = padd(
        padd(
            pscale(pmul(ppow(t1, 2), pmul(z1, z2)), 6),
            pscale(pmul(pmul(t1, t2), pmul(z1, z2)), -20),
        ),
        pscale(pmul(ppow(t2, 2), pmul(z1, z2)), 6),
    )

    ell2 = ppow(ell, 2)
    ell3 = ppow(ell, 3)

    P5 = padd(
        padd(
            pmul(padd(pscale(z1, remote[0]), pscale(z2, remote[1])), ell2),
            pmul(padd(pscale(c3, remote[2]), pscale(s3, remote[3])), ell),
        ),
        padd(pscale(c5, remote[4]), pscale(s5, remote[5])),
    )
    P6 = padd(
        padd(
            padd(
                pscale(ell3, remote[6]),
                pmul(padd(pscale(c2, remote[7]), pscale(s2, remote[8])), ell2),
            ),
            pmul(padd(pscale(c4, remote[9]), pscale(s4, remote[10])), ell),
        ),
        padd(pscale(c6, remote[11]), pscale(s6, remote[12])),
    )
    B3 = padd(
        pmul(padd(pscale(z1, remote[13]), pscale(z2, remote[14])), ell),
        padd(pscale(c3, remote[15]), pscale(s3, remote[16])),
    )
    B4 = padd(
        padd(
            pscale(ell2, remote[17]),
            pmul(padd(pscale(c2, remote[18]), pscale(s2, remote[19])), ell),
        ),
        padd(pscale(c4, remote[20]), pscale(s4, remote[21])),
    )

    q_in = padd(pmul(z2, padd(py, px, -k)), {(2, 0): -d})
    H = padd(
        {(2, 0): Q(1), (0, 2): -b, (3, 0): u, (2, 1): v, (0, 3): Q(1)},
        padd(pmul(q_in, q_in), pscale(pmul(ppow(px, 2), ppow(z2, 2)), g * g)),
        -1,
    )
    D2 = {(2, 0): X, (1, 1): Y, (0, 2): T}
    Psi = padd(
        padd(pscale(one, C / 2), {(1, 0): L / 3, (0, 1): N / 3}),
        pscale(D2, Q(1, 4)),
    )
    K = padd(padd(H, P5, delta), P6, delta * delta)
    R_pot = padd(padd(Psi, B3, delta / 4), B4, (delta * delta) / 5)

    exp_dx = padd(pscale(pdy(K), -1), pmul(px, R_pot), eps)
    exp_dy = padd(pdx(K), pmul(py, R_pot), eps)

    dx, dy = field_pair
    assert dx == exp_dx and dy == exp_dy

    # Exact Euler angular identity: x*g - y*f = sum_{m=1}^5 (m+1) K^{(m+1)}
    lhs_euler = padd(pmul(px, dy), pmul(py, dx), -1)
    rhs_euler: Poly = {}
    for m in range(1, 6):
        rhs_euler = padd(rhs_euler, phomog(K, m + 1), m + 1)
    assert lhs_euler == rhs_euler

    # Exact degree-4 divergence identity
    div = padd(pdx(dx), pdy(dy))
    exp_div = pscale(
        padd(
            padd(
                padd(pscale(one, C), {(1, 0): L, (0, 1): N, (2, 0): X, (1, 1): Y, (0, 2): T}),
                B3,
                Q(5, 4) * delta,
            ),
            B4,
            Q(6, 5) * delta * delta,
        ),
        eps,
    )
    assert div == exp_div

    # Rational-approximation perturbation budgets on Scale 2:
    # |tau| = |r_d / sqrt(d) - 1| = (d - r_d^2) / (sqrt(d)*(r_d + sqrt(d))) < 13 * 10^-220.
    tau = Q(13, 10**220)
    extra_form = (4000 / eps + 20) * tau
    extra_dens = 100 * tau
    assert (10**5 * delta + 10**4 * delta**2) / eps + 10**4 * delta + extra_form < Q("1e-80")
    assert 10**4 * delta + 20 * tau < Q("1e-210")
    assert 10**3 * delta + extra_dens < Q("1e-200")


if __name__ == "__main__":
    check_rational(read_rational_field(rows("field_rational_h5.tsv")))
    print(
        "40 exact rational quintic coefficients over Q (12 degree-5 terms), Euler angular, "
        "degree-4 divergence, and rational-perturbation budgets verified."
    )
