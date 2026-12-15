"""Emit one row per unordered pair of the 52 open return brackets (1,326 pairs)."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from .sections import verify_sections

if not __debug__:
    raise RuntimeError("Enable assertions")


def classify(a: tuple[str, Fraction, Fraction], b: tuple[str, Fraction, Fraction]) -> str:
    f, l, r = a
    g, s, t = b
    if not (l < r and s < t):
        raise ValueError("Empty bracket")
    if (f == "Remote") != (g == "Remote"):
        return "scale"
    if f == "Remote" and g == "Remote":
        if r < s or t < l:
            return "remote"
        raise ValueError(f"Overlapping remote brackets {a} {b}")
    overlap = min(r, t) - max(l, s)
    if overlap < 0:
        return "gap"
    if overlap == 0:
        return "touch"
    if {f, g} == {"Pocket", "Outer"} and max(r, t) < 0:
        return "rectangle"
    raise ValueError(f"Unjustified overlap {a} {b}")


def main() -> None:
    bands = verify_sections()
    roots = [int(x) for x in Path("data/roots_h5.txt").read_text(encoding="utf-8").split()]
    assert len(roots) == 22
    h = Fraction(Path("data/remote_h5.txt").read_text(encoding="utf-8").split()[-1])
    assert h > 0
    # Open remote return brackets in t^2 = h * X_*, X_* in (r_j - 0.01, r_j + 0.01).
    bands += [("Remote", h * Fraction(rn - 1, 100), h * Fraction(rn + 1, 100)) for rn in roots]
    assert len(bands) == 52
    tally: Counter[str] = Counter()
    for (i, a), (j, b) in combinations(enumerate(bands, 1), 2):
        label = classify(a, b)
        tally[label] += 1
        print(i, j, label, sep=",")
    assert tally == {"gap": 381, "touch": 44, "rectangle": 10, "scale": 660, "remote": 231}


if __name__ == "__main__":
    main()
