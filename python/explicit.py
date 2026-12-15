"""Generate the 1,326-pair separation report from the 52 enlarged energy strips."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def read(path: str) -> list[list[str]]:
    return [
        s.split()
        for s in Path(path).read_text(encoding="utf-8").splitlines()
        if s.strip()
    ]


def budgets(delta: Q, eta: Q, eps: Q) -> Q:
    assert delta > 0 and eps > 0 and eta == 0
    p, k, g, d, u, v, b, *other = (Q(z) for z, in read("data/params.txt"))
    rem = [Q(z) for z, in read("data/remote_h5.txt")]
    assert len(rem) == 23
    h = rem[22]
    assert Q(".04") < d < 1 and max(map(abs, [p, k, g, b, *other])) < 1
    assert abs(u) < 2 and abs(v) < 3
    assert sum(map(abs, rem[0:6])) < Q("0.5")
    assert sum(map(abs, rem[6:13])) < Q("0.1")
    assert sum(map(abs, rem[13:17])) < 4
    assert sum(map(abs, rem[17:22])) < 2
    assert Q("0.16") < h < Q("0.17")

    # Scale 1 (fixed collars): lambda = 10^-18 gives the largest quintic correction.
    assert 500 * 5 * 202 < 10**6
    for radius, inv in ((10, 10**6), (101, 10**4)):
        hessian = 2 * (12 * 29 * radius**2 + 36 * radius + 4)
        assert hessian * inv**2 < 10**17
    assert 4 * Q("1.1e-19") * 10**17 < 1
    # On |xi|_inf <= 101, |U_r xi|_inf <= 202, harmonic coeff sum <= 2^m -> |P5| < 10^13, |P6| < 10^15, |B3| < 3e8, |B4| < 6e10.
    assert Q("0.5") * 404**5 < 10**13
    assert Q("0.1") * 404**6 < 10**15
    assert 4 * 404**3 < 3 * 10**8
    assert 2 * 404**4 < 6 * 10**10
    lam_inv = 10**18
    assert (delta * lam_inv / eps) * 10**12 + (delta**2 * lam_inv**2 / eps) * 10**14 + (
        delta * lam_inv
    ) * 10**11 < Q("1e-80")
    assert (delta * lam_inv) * 10**10 + (delta**2 * lam_inv**2) * 10**12 < Q("1e-80")

    # Scale 2 (remote polar chart, X_* in [0.99, 6.01], 0.32 < r < 1.30, |z|_inf <= 1.3):
    small, large = Q("0.32"), Q("1.30")
    assert 3 * 101 * 10**18 * delta < Q("1e-219") < small
    assert small**2 < Q("0.8") ** 2 * h * Q("0.99")
    assert h * Q("6.01") * Q("1.25") ** 2 < large**2
    # Rationalization error |tau| < 13 * 10^-220 and lower-degree Scale-1 terms:
    tau = Q(13, 10**220)
    assert (10**5 * delta + 10**4 * delta**2) / eps + 10**4 * delta + (4000 / eps + 20) * tau < Q(
        "1e-80"
    )
    assert 10**3 * delta + 100 * tau < Q("1e-80")
    assert h * h * Q("0.99") ** 2 > Q("0.025")

    # Displacement & variational transfer inequalities (Theorem 3.1):
    period, jac, density = 10**6, 2 * 10**8, 10**8
    K, dK = 10**17, 10**36
    assert jac * density < K and jac * density * (10**8 + 10**19) < dK
    assert 2 * eps * 10**18 < 1
    travel = 4 * period * 10**10 * eps
    assert travel < Q("1e-24")
    assert period * (2 * Q("1e-80") + K * travel) < Q("1e-73")
    error = period * (jac * Q("1e-80") + dK * travel + 2 * eps * 10**18 * K)
    assert error < Q("1e-60")
    # Smallest remote I_0' factor > 26 * 6.63e-48 > 1e-46 >> error < 1e-60:
    assert eps * (Q("1e-46") - error) > Q(1, 10**171)
    assert eps * (Q("1e-39") - error) / 2000 > Q(1, 10**163)
    return h


def classification(left: list, right: list) -> str:
    _, f, a, b, _ = left
    _, g, c, d, _ = right
    assert a < b and c < d
    if (f == "Remote") != (g == "Remote"):
        return "spatial"
    assert b < c or d < a, (left, right)
    return "energy"


def build_strips(logfile: str, h: Q) -> list[list]:
    levels = read("data/levels.tsv")
    expected: list[list] = []
    for (idx, family, center, width), label in zip(
        read("data/centers.tsv"), read(logfile), strict=True
    ):
        i = len(expected) + 1
        e, r = Q(center), Q(width)
        factor = 10**72 if family == "Far" else 1
        lo, hi = (e - 2 * r) * factor, (e + 2 * r) * factor
        a, b = levels[int(idx) : int(idx) + 2]
        assert a[0] == b[0] == family and Q(a[1]) < lo < hi < Q(b[1])
        mode = "attracting" if b[2] == "-1" else "repelling"
        assert label[:3] == [str(i), family, mode]
        expected.append([str(i), family, lo, hi, mode])
    assert len(expected) == 30

    roots = [int(x) for x in Path("data/roots_h5.txt").read_text(encoding="utf-8").split()]
    assert len(roots) == 22
    for j, rn in enumerate(roots, 1):
        # Enlarged remote strip X_* in [r_j - 0.02, r_j + 0.02], E = -h^2 * X_*^2.
        lo = -h * h * Q(rn + 2, 100) ** 2
        hi = -h * h * Q(rn - 2, 100) ** 2
        mode = "attracting" if j % 2 == 1 else "repelling"
        expected.append([str(30 + j), "Remote", lo, hi, mode])

    assert len(expected) == 52
    assert Counter(row[4] for row in expected) == {"attracting": 26, "repelling": 26}
    return expected


def run(logfile: str, write_tables: bool = False) -> None:
    witness = dict(read("data/witness_h5.tsv"))
    delta, eta, eps = Q(witness["delta"]), Q(witness["eta"]), Q(witness["epsilon"])
    h = budgets(delta, eta, eps)
    expected = build_strips(logfile, h)

    if write_tables:
        strip_lines = ["id\tfamily\tlower_E\tupper_E\tstability"] + [
            "\t".join(str(x) for x in row) for row in expected
        ]
        Path("data/strips_h5.tsv").write_text("\n".join(strip_lines) + "\n", encoding="utf-8")
    else:
        assert [[str(x) for x in row] for row in expected] == read("data/strips_h5.tsv")[1:]

    pair_lines = ["i\tj\treason"]
    counts: Counter[str] = Counter()
    for a, b in combinations(expected, 2):
        r = classification(a, b)
        counts[r] += 1
        pair_lines.append(f"{a[0]}\t{b[0]}\t{r}")
    assert counts == {"energy": 666, "spatial": 660}

    if write_tables:
        Path("data/strip_pairs_h5.tsv").write_text("\n".join(pair_lines) + "\n", encoding="utf-8")
    for line in pair_lines:
        print(line)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[2] == "--write":
        run(sys.argv[1], write_tables=True)
    else:
        run(sys.argv[1])
