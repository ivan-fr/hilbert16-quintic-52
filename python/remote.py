"""Interval quadrature of all 44 remote quintic strip faces (mpmath.iv).

Run from the repository root.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import sys
from mpmath import iv, mp

if not __debug__:
    raise RuntimeError("Enable assertions")

mp.dps = 115
iv.prec = 460
R = iv.mpf
N = 4096
N_HALF = N // 2
SCALE = 10**64


def read(name: str) -> list:
    return [R(v) for v in Path("data", name).read_text(encoding="utf-8").split()]


def read_roots() -> list[int]:
    roots = [int(v) for v in Path("data/roots_h5.txt").read_text(encoding="utf-8").split()]
    assert len(roots) == 22
    return roots


def nodes(params: list, coeff: list):
    p, k, g, d, _, _, _, _, _, X, Y, T, _ = params
    assert len(coeff) == 23
    p5c, p6c, b3c, b4c, h = coeff[0:6], coeff[6:13], coeff[13:17], coeff[17:22], coeff[22]
    assert R("0.16") < h < R("0.17")
    root = iv.sqrt(d)
    shift = (p - k) / root
    # Analytic strip & coefficient bounds used in the Fourier tail.
    assert abs((shift**2 + g**2 / d - 4) / 8) < R(".216")
    assert abs(shift / 2) < R(".043")
    assert sum(map(abs, p5c)) < R("0.5")
    assert sum(map(abs, p6c)) < R("0.1")
    assert sum(map(abs, b3c)) < R("4")
    assert sum(map(abs, b4c)) < R("2")
    xx = (X + p * Y + p * p * T) / d
    assert 102 * (abs(xx + T) + abs(xx - T) + abs((Y + 2 * T * p) / root)) < 600

    # Binary-tree angle doubling: only 11 transcendental sin/cos calls for all 2048 antipodal pairs.
    dth = iv.pi / N_HALF
    s0, c0 = iv.sin(dth), iv.cos(dth)
    tab = [(s0, c0)]
    for _ in range(1, 11):
        s0, c0 = 2 * s0 * c0, c0 * c0 - s0 * s0
        tab.append((s0, c0))

    for i in range(N_HALF):
        s1, c1 = R(0), R(1)
        for bit in range(11):
            if i & (1 << bit):
                sb, cb = tab[bit]
                s1, c1 = s1 * cb + c1 * sb, c1 * cb - s1 * sb
        s2, c2 = 2 * s1 * c1, c1 * c1 - s1 * s1
        s3, c3 = s2 * c1 + c2 * s1, c2 * c1 - s2 * s1
        s4, c4 = 2 * s2 * c2, c2 * c2 - s2 * s2
        s5, c5 = s4 * c1 + c4 * s1, c4 * c1 - s4 * s1
        s6, c6 = 2 * s3 * c3, c3 * c3 - s3 * s3
        x = c1 / root
        y = s1 + p * x
        q = ((y - p * x) * (y - k * x) - d * x * x) ** 2 + (g * x * (y - p * x)) ** 2
        density = X * x * x + Y * x * y + T * y * y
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
        yield q, density, P5, P6, B3, B4


def radius(q, a, b):
    """Scalar Newton locates a midpoint; certify both bracket faces independently."""
    Q = mp.mpf(q.mid)
    A = mp.mpf(a.mid)
    B = mp.mpf(b.mid)
    x = mp.power(Q, mp.mpf("-0.25"))
    for _ in range(7):
        x2 = x * x
        x3 = x2 * x
        x4 = x2 * x2
        x -= (x4 * (Q - A * x - B * x2) - 1) / (x3 * (4 * Q - 5 * A * x - 6 * B * x2))
    center = R(mp.nstr(x, 105))
    z = center + R(["-1e-90", "1e-90"])
    assert 0 < z and z < R("1.8") and 4 * q - 5 * a * z - 6 * b * z * z > 0
    assert z.a**4 * (q - a * z.a - b * z.a**2) < 1
    assert z.b**4 * (q - a * z.b - b * z.b**2) > 1
    return z


def expected_sign(face_idx: int) -> int:
    # face_idx = 2*s + (0 for left side=-1, 1 for right side=+1), strip j = s + 1.
    s = face_idx // 2
    side = -1 if face_idx % 2 == 0 else 1
    sigma = -1 if (s + 1) % 2 == 1 else 1
    return side * sigma


def check_row(face_idx: int, enclosure, row: tuple[int, int, int]) -> None:
    index, lo, hi = row
    assert face_idx == index and hi == lo + 1
    sgn = expected_sign(face_idx)
    assert (lo > 10**15 if sgn > 0 else hi < -(10**15))
    assert lo < enclosure * SCALE and enclosure * SCALE < hi


def _worker(face_jobs: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    mp.dps = 115
    iv.prec = 460
    coeff = read("remote_h5.txt")
    h = coeff[22]
    grid = list(nodes(read("params.txt"), coeff))
    assert len(grid) == N_HALF
    err = R(["-1e-85", "1e-85"])
    out: list[tuple[int, int, int]] = []
    for face_idx, rn, side in face_jobs:
        t = iv.sqrt(h * R(rn + side) / 100)
        t2 = t * t
        acc = R(0)
        for q, D2, P5, P6, B3, B4 in grid:
            tP5 = t * P5
            t2P6 = t2 * P6
            for sgn in (1, -1):
                a = tP5 if sgn == 1 else -tP5
                b3s = B3 if sgn == 1 else -B3
                r = radius(q, a, t2P6)
                r2 = r * r
                r4 = r2 * r2
                tr = t * r
                t2r2 = tr * tr
                acc += r4 * (D2 / 4 + tr * b3s / 4 + t2r2 * B4 / 5)
        value = acc / N + err
        scaled = value * SCALE
        lo = int(mp.floor(scaled.a))
        hi = int(mp.ceil(scaled.b))
        assert hi == lo + 1, f"Face {face_idx} width exceeded 1 ULP: [{lo}, {hi}]"
        check_row(face_idx, value, (face_idx, lo, hi))
        out.append((face_idx, lo, hi))
    return out


def main() -> None:
    write_mode = sys.argv[1:] == ["--write"]
    roots = read_roots()
    # Fourier tail rational check: N*rho = 4096/20 > 204, 7^102 - 1 > 46 * 10^82.
    assert N > 204 * 20 and 7**102 - 1 > 46 * 10**82

    jobs = [
        (2 * s + (0 if side == -1 else 1), rn, side)
        for s, rn in enumerate(roots)
        for side in (-1, 1)
    ]
    workers = min(4, os.cpu_count() or 1)
    buckets = [jobs[w::workers] for w in range(workers)]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_worker, buckets))
    else:
        parts = [_worker(jobs)]
    computed = sorted((row for part in parts for row in part), key=lambda r: r[0])
    assert len(computed) == 44

    lines = [f"{i}\t{lo}\t{hi}" for i, lo, hi in computed]
    if write_mode:
        Path("data/bounds_h5.tsv").write_text("\n".join(lines) + "\n", encoding="utf-8")
        print("Wrote data/bounds_h5.tsv (44 remote strip faces).", file=sys.stderr)
    else:
        expected = [
            tuple(map(int, row.split()))
            for row in Path("data/bounds_h5.tsv").read_text(encoding="utf-8").splitlines()
            if row.strip()
        ]
        assert computed == expected, "Mismatch against data/bounds_h5.tsv"
    for line in lines:
        print(line)


if __name__ == "__main__":
    main()
