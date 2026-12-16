"""Generate Lean integer input modules from exact data/, or verify zero drift."""

from __future__ import annotations

from fractions import Fraction
from itertools import groupby
from pathlib import Path
import sys


def scaled(s: str, digits: int) -> int:
    n = Fraction(s) * (10**digits)
    if n.denominator != 1:
        raise ValueError(f"Non-terminating value at scale 10^{digits}: {s}")
    return int(n)


def emit(name: str, typ: str, values: list) -> str:
    return (
        f"def {name} : List ({typ}) := [\n  "
        + ",\n  ".join(map(str, values))
        + "\n]\n"
    )


def rows(data: Path, name: str) -> list[list[str]]:
    return [
        line.split()
        for line in (data / name).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]


def main() -> int:
    write_mode = sys.argv[1:] == ["--write"]
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("Usage: python3 lean/bind.py [--write]")

    lean_dir = Path(__file__).resolve().parent
    data = lean_dir.parent / "data"
    families = ("Pocket", "Outer", "Merged", "Cap", "Far")

    # 1. Input.lean: levels, params, remote, rootNums, bounds (44 remote strip faces)
    level_rows = rows(data, "levels.tsv")
    groups = []
    for expected, (name, group) in zip(
        families, groupby(level_rows, lambda row: row[0]), strict=True
    ):
        if name != expected:
            raise ValueError(f"Unexpected family {name}")
        pairs = [(scaled(h, 18), int(sign)) for _, h, sign in group]
        groups.append(f"  -- {name}\n  {pairs}")

    params_raw = (data / "params.txt").read_text(encoding="utf-8").split()
    remote_raw = (data / "remote_h5.txt").read_text(encoding="utf-8").split()
    roots_raw = [int(x) for x in (data / "roots_h5.txt").read_text(encoding="utf-8").split()]
    bounds_raw = [tuple(map(int, r)) for r in rows(data, "bounds_h5.tsv")]

    assert len(params_raw) == 13
    assert len(remote_raw) == 23
    assert len(roots_raw) == 22
    assert len(bounds_raw) == 44

    input_src = (
        "def levels : List (List (Int × Int)) := [\n"
        + ",\n".join(groups)
        + "\n]\n"
        + f"def params : List Int := {[scaled(s, 90) for s in params_raw]}\n"
        + f"def remote : List Int := {[scaled(s, 110) for s in remote_raw]}\n"
        + f"def rootNums : List Int := {roots_raw}\n"
        + emit("bounds", "Nat × Int × Int", bounds_raw)
    )

    # 2. FixedData.lean: triple, taylor (309 rows), centers (30 rows), published (52 strips), rouche (22 rows)
    witness_rows = rows(data, "witness_h5.tsv")
    assert [k for k, _ in witness_rows] == ["delta", "eta", "epsilon", "d", "r_d"]
    assert witness_rows[3][1] == params_raw[3]

    taylor_raw = [tuple(map(int, r)) for r in rows(data, "taylor_h5.tsv")]
    assert len(taylor_raw) == 309

    centers_raw = [
        (int(i), families.index(n), scaled(h, 90), scaled(r, 90))
        for i, n, h, r in rows(data, "centers.tsv")
    ]
    assert len(centers_raw) == 30

    strips_raw = rows(data, "strips_h5.tsv")
    assert strips_raw[0] == ["id", "family", "lower_E", "upper_E", "stability"]
    all_fams = families + ("Remote",)
    published_raw = [
        (
            int(i),
            all_fams.index(n),
            scaled(a, 224),
            scaled(b, 224),
            {"attracting": -1, "repelling": 1}[s],
        )
        for i, n, a, b, s in strips_raw[1:]
    ]
    assert len(published_raw) == 52

    expected_rouche_keys = [
        "tiles",
        "arcs_per_tile",
        "total_checks",
        "rho",
        "t_disk",
        "x_eval",
        "r_cauchy",
        "taylor_order",
        "n_quad",
        "eta_28_count",
        "eta_36_count",
        "eta_43_count",
        "eta_50_count",
        "eta_57_count",
        "q_re_min",
        "q_abs_min",
        "rouche_margin_min",
        "m_int_max",
        "x_disk_min",
        "fourier_tail_max",
        "cauchy_val_max",
        "cauchy_der_max",
    ]
    rouche_rows = rows(data, "rouche_h5.tsv")
    assert [r[0] for r in rouche_rows] == expected_rouche_keys
    rouche_raw = [(int(n), int(d)) for _, n, d in rouche_rows]
    assert len(rouche_raw) == 22

    fixed_src = (
        emit("triple", "Int", [scaled(v, 240) for _, v in witness_rows[:3]])
        + emit("taylor", "Nat × Int × Int", taylor_raw)
        + emit("centers", "Nat × Nat × Int × Int", centers_raw)
        + emit("published", "Nat × Nat × Int × Int × Int", published_raw)
        + emit("rouche", "Int × Int", rouche_raw)
    )

    # 3. RationalData.lean: sqrtDRat (scaled by 10^220) and 40 rationalTerms (scaled by Mq = 60 * 10^1920)
    sqrt_d_str = (data / "sqrt_d_rat.txt").read_text(encoding="utf-8").strip()
    assert witness_rows[4][1] == sqrt_d_str
    sqrt_d_int = scaled(sqrt_d_str, 220)

    mq = 60 * (10**1920)
    rat_rows = rows(data, "field_rational_h5.tsv")
    assert len(rat_rows) == 40
    rat_terms = []
    for comp_s, i_s, j_s, num_s, den_s in rat_rows:
        num, den = int(num_s), int(den_s)
        if (num * mq) % den != 0:
            raise ValueError(f"Denominator does not divide Mq: {den}")
        rat_terms.append((int(comp_s), int(i_s), int(j_s), (num * mq) // den))

    rat_src = f"def sqrtDRat : Int := {sqrt_d_int}\n" + emit(
        "rationalTerms", "Nat × Nat × Nat × Int", rat_terms
    )

    targets = [
        (lean_dir / "Input.lean", input_src, "Input.lean"),
        (lean_dir / "FixedData.lean", fixed_src, "FixedData.lean"),
        (lean_dir / "RationalData.lean", rat_src, "RationalData.lean"),
    ]
    for path, content, label in targets:
        if write_mode:
            path.write_text(content, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != content:
            raise SystemExit(f"Lean data mismatch in {label}; run python3 lean/bind.py --write")
    print(f"Lean data binding {'written' if write_mode else 'verified'}: Input.lean, FixedData.lean, RationalData.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
