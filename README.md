# H(5) >= 52 — An Explicit Rational Planar Quintic Vector Field with Fifty-Two Hyperbolic Limit Cycles

[**Read the preprint (PDF)**](paper/Hilbert16_Quintic_52.pdf) · [LaTeX source](paper/Hilbert16_Quintic_52.tex) · [Exact rational field (40 monomials)](data/field_rational_h5.tsv) · [52 strips](data/strips_h5.tsv) · [1,326 disjoint pairs](data/strip_pairs_h5.tsv) · [Python/Arb verifier](python/) · [Pure-stdlib Julia verifier](julia/) · [Lean 4.36.0 proof](lean/)

**Ivan Bešević** (Independent Researcher · [ORCID 0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)) · December 2026

This repository contains the explicit construction, exact rational certificate data, **triple-independent verification suite** (Python/Arb + zero-package pure-stdlib Julia + self-contained **Lean 4.36.0** kernel proof), 5-job cross-checked CI pipeline, and publication manuscript establishing the new certified lower bound

$$H(5) \ge 52$$

for the second part of Hilbert's 16th problem in degree five, realized by a **single explicit planar polynomial vector field $(f, g) \in \mathbb{Q}[x, y]^2$ of exact degree $5$** possessing at least **52 strictly hyperbolic, pairwise-disjoint limit cycles** (**26 attracting** and **26 repelling**).

## Record Progression

| Degree $d$ | Benchmark | Field | Certified Lower Bound | Gain vs. Classical Record |
| :---: | :--- | :---: | :---: | :--- |
| 2 | Chen–Wang (1979); Shi (1980) | $\mathbb{R}$ | 4 | — |
| 3 | Li–Liu–Yang (2009) | $\mathbb{R}$ | 13 | — |
| 3 | Gerko (2026); Bešević (2026) | $\mathbb{Q}$ | 30 | +17 vs. 13 (+130.8%) |
| 4 | Prohens–Torregrosa (2019) | $\mathbb{R}$ | 28 | — |
| 4 | Bešević (`hilbert16-quartic-40`, DOI `10.5281/zenodo.25148325`) | $\mathbb{Q}$ | 40 | +12 vs. 28 (+42.9%) |
| 5 | Li–Liu–Yang (2009) | $\mathbb{R}$ | 37 | — |
| **5** | **This work (`hilbert16-quintic-52`)** | **$\mathbb{Q}$** | **52 (`30 + 22`)** | **+15 vs. 37 (+40.5%); +12 vs. H(4) >= 40** |

## The Explicit Rational Quintic Vector Field

Let $H(w) = H_2(w) + H_3(w) - Q_4(w)$ and $\Psi(w) = C/2 + (Lx + Ny)/3 + D_2(w)/4$ be the certified quartic Hamiltonian and quadratic radial potential of the fixed-scale cubic base system (`data/params.txt`), let $r_d \in \mathbb{Q}$ be the 220-digit rational approximation to $\sqrt{d}$ (`data/sqrt_d_rat.txt` / `data/witness_h5.tsv`, satisfying $1/5 < r_d < 1/4$ and $0 < d - r_d^2 < 10^{-220}$), and define the rational linear map $U_r(x, y) = (r_d x, y - p x)$.

With homogeneous harmonic polynomials $P_5, P_6, B_3, B_4 \in \mathbb{Q}[z_1, z_2]$ of degrees $5, 6, 3, 4$ (`data/remote_h5.txt`) and scale parameters $\delta = 10^{-240}$, $\varepsilon = 10^{-120}$, define
$$K_{\delta, r}(w) = H(w) + \delta P_5(U_r w) + \delta^2 P_6(U_r w), \qquad R_{\delta, r}(w) = \Psi(w) + \frac{\delta}{4} B_3(U_r w) + \frac{\delta^2}{5} B_4(U_r w).$$
The explicit rational quintic vector field is
$$\dot{x} = f(x, y) = -\partial_y K_{\delta, r}(x, y) + \varepsilon x R_{\delta, r}(x, y), \qquad \dot{y} = g(x, y) = \partial_x K_{\delta, r}(x, y) + \varepsilon y R_{\delta, r}(x, y).$$

- **Exact degree 5 over $\mathbb{Q}$**: `40` nonzero rational monomials (`20` in $f$, `20` in $g$, `12` degree-5 terms) recorded in exact reduced numerator/denominator form in [`data/field_rational_h5.tsv`](data/field_rational_h5.tsv).
- **Scale 1 (Fixed bounded scale, 30 cycles)**: Preserves all `30` hyperbolic limit cycles (`15` attracting, `15` repelling) across five disjoint period-annulus families (`10 + 12 + 5 + 2 + 1 = 30`), independently verified from [`data/arcs.txt.gz`](data/arcs.txt.gz), [`data/levels.tsv`](data/levels.tsv), [`data/centers.tsv`](data/centers.tsv), and [`data/centers.txt.gz`](data/centers.txt.gz).
- **Scale 2 (Remote scale $|w| \sim \delta^{-1} = 10^{240}$, 22 cycles)**: Realizes `22` concentric strictly alternating hyperbolic limit cycles (`11` attracting, `11` repelling) centered at the rational Chebyshev nodes on $[1.01, 5.99]$ (`data/roots_h5.txt`), with `524,288` complex-tile Rouché analyticity checks (`data/rouche_h5.tsv`), minimum face flux $\ge 1.491 \times 10^{-48}$, minimum strip-wide hyperbolicity factor $\ge 6.634 \times 10^{-48}$, all `44` faces independently enclosed in [`data/bounds_h5.tsv`](data/bounds_h5.tsv), global form perturbation $|\alpha - \alpha_0| < 10^{-95} < 10^{-80}$, and sharpened return-map displacement error $< 10^{-110}$ across `131,072` interval collar boxes.
- **Global disjointness**: All $\binom{52}{2} = 1{,}326$ pairs are strictly separated and emitted identically by Python, Julia, and Lean:
  - [`data/strip_pairs_h5.tsv`](data/strip_pairs_h5.tsv): `666` `energy` (`435` fixed–fixed + `231` remote–remote) + `660` `spatial` (`30 × 22` cross-scale).
  - [`data/pairs_h5.csv`](data/pairs_h5.csv): `381` `gap` + `44` `touch` + `10` `rectangle` + `660` `scale` + `231` `remote`.

## Repository Structure

```text
hilbert16-quintic-52/
├── data/
│   ├── SHA256SUMS                # Cryptographic integrity manifest for all 16 data files
│   ├── params.txt                # 13 exact 90-digit base cubic parameters
│   ├── levels.tsv                # 35 fixed-scale energy levels across 5 families
│   ├── arcs.txt.gz               # Exact polynomial arc certificates for all 35 fixed-scale ovals
│   ├── centers.tsv, centers.txt.gz # 30 fixed-scale local center strips & contours
│   ├── sqrt_d_rat.txt            # 220-digit rational approximation r_d to sqrt(d)
│   ├── witness_h5.tsv            # delta, eta, epsilon, d, r_d
│   ├── remote_h5.txt             # 23 exact 95-digit remote quintic parameters (P5, P6, B3, B4, h)
│   ├── roots_h5.txt              # 22 remote Chebyshev strip centers (x 100)
│   ├── rouche_h5.tsv             # Certified 4,096-tile x 128-arc (524,288-check) Rouche summary
│   ├── field_rational_h5.tsv     # 40 exact rational monomials of (f, g) in Q[x, y]^2
│   ├── taylor_h5.tsv             # 309 certified Lagrange Taylor enclosures (UNIT = 10^80)
│   ├── bounds_h5.tsv             # 44 certified remote strip face enclosures (SCALE = 10^64)
│   ├── strips_h5.tsv             # All 52 exact rational enlarged annular strips
│   ├── strip_pairs_h5.tsv        # All 1,326 explicit strip pair separations
│   └── pairs_h5.csv              # All 1,326 open return-bracket pair classifications
├── python/                       # Modular Python / Arb (python-flint) + mpmath verifier
├── tests/                        # 26 mutation, Rouche, transfer & rejection unit tests
├── julia/                        # Independent zero-package pure-stdlib Julia verifier
├── lean/                         # Self-contained Lean 4.36.0 kernel proof & report emitters
├── verifier/
│   └── verify_h5_52.py           # Zero-dependency Python 3 stdlib quick verifier (< 0.1 s)
├── paper/
│   ├── Hilbert16_Quintic_52.tex  # Publication-grade AMS LaTeX manuscript
│   ├── Hilbert16_Quintic_52.pdf  # Compiled PDF (0 warnings)
│   ├── generate_figures.py       # Reproducible quantitative figure generator
│   └── figures/                  # 3 quantitative mathematical vector PDF figures
├── .github/workflows/ci.yml      # 5-job cross-checked CI (python, julia, lean, cross-check, paper)
├── CITATION.cff
└── LICENSE                       # MIT License
```

## Triple-Independent Verification

### 1. Verify Data Integrity
```bash
sha256sum -c data/SHA256SUMS
```

### 2. Python / Arb (`python-flint`) + `mpmath` Suite
```bash
python3 verifier/verify_h5_52.py
python -m pip install -r python/requirements.txt
python python/sections.py
python python/critical.py
python -m unittest discover -s tests
python python/field_rational.py
python python/verify.py
python -m python.cover
python -m python.hyperbolic | tee signs.txt
python python/rouche.py | diff -u data/rouche_h5.tsv -
python python/transfer.py
python python/disk.py | diff -u data/taylor_h5.tsv -
python python/disk.py --faces
python python/remote.py | diff -u data/bounds_h5.tsv -
python python/explicit.py signs.txt | diff -u data/strip_pairs_h5.tsv -
python -m python.pairs | diff -u data/pairs_h5.csv -
```

### 3. Pure-Stdlib Julia Suite (Zero External Packages)
```bash
julia --startup-file=no julia/sections.jl
julia --startup-file=no julia/field_rational.jl
julia --startup-file=no julia/verify.jl
julia --startup-file=no julia/cover.jl
julia --startup-file=no julia/hyperbolic.jl | tee signs.txt
julia -t auto --startup-file=no julia/rouche.jl | diff -u data/rouche_h5.tsv -
julia -t auto --startup-file=no julia/transfer.jl
julia -t auto --startup-file=no julia/disk.jl | diff -u data/taylor_h5.tsv -
julia -t auto --startup-file=no julia/remote.jl | diff -u data/bounds_h5.tsv -
julia --startup-file=no julia/explicit.jl signs.txt | diff -u data/strip_pairs_h5.tsv -
julia --startup-file=no julia/pairs.jl | diff -u data/pairs_h5.csv -
```

### 4. Self-Contained Lean 4.36.0 Kernel Proof & Reports
```bash
python3 lean/bind.py
cd lean
lake build
lake env lean Audit.lean | diff -u expected.txt -
lake env lean --run ExplicitReport.lean | diff -u ../data/strip_pairs_h5.tsv -
lake env lean --run Report.lean | diff -u ../data/pairs_h5.csv -
```

All 24 verified theorems depend strictly on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, or no axioms), with zero `sorry`, zero `admit`, zero `axiom`, and zero `native_decide`.

## Scope of Formal Verification (Lean 4.36.0 vs. Interval Certification vs. Analytical Proof)

- **Kernel-checked in Lean 4.36.0**: All finite algebraic, polynomial, and rational-inequality claims bound directly from `data/` by `lean/bind.py`: the exact 40-monomial rational quintic field `(f, g)` and its Euler/divergence identities (`WitnessRational.coefficients`), the separating rectangle Bernstein barrier (`Separation.rectangle`), the degree-308 finite Taylor remainder `m = 85..308` (`Remote.tail`), all 22 translated remote strips (`Remote.allRemoteSlopes`), all 44 signed face enclosures (`Quintic52.outerSigns`), the rational Fourier and Cauchy tail budgets derived from the bound `data/rouche_h5.tsv` summary (`Remote.roucheBudgets`), the exact rational Scale-1 and Scale-2 transfer inequalities (`Fixed.scale1Transfer`, `Fixed.scale2Transfer`), and all 1,326 pairwise separations (emitting `pairs_h5.csv` and `strip_pairs_h5.tsv` directly from kernel definitions).
- **Independently certified by Python/Arb (`python-flint` + `mpmath`) and zero-package zero-float Julia**: All 35 fixed-scale closed level ovals, gradient covers, and 30 local Picard–Fuchs ODE systems; all 524,288 complex-tile Rouché inequalities (`data/rouche_h5.tsv`, byte-for-byte identical between Python/Arb and Julia); all 309 Lagrange–Bürmann Taylor enclosures (`data/taylor_h5.tsv`, byte-for-byte identical); all 44 direct $N = 4{,}096$ radius-bracketing face integrals (`data/bounds_h5.tsv`, byte-for-byte identical, plus 4,096-bit Arb check); and all 131,072 interval sub-boxes of the Scale-2 collar geometry plus exact polynomial perturbation bounds on both scales (`transfer.py` and `transfer.jl`).
- **Classical analytical proofs in the manuscript**: Continuous-time return-map persistence and Liouville's multiplier formula (Theorem 3.1), Rouché's theorem and the holomorphic implicit function theorem connecting the 524,288 tile checks to holomorphy of $G(X_*)$, Poisson summation and Cauchy remainder formulas, and the Scale-1 base collar geometry cited from the cubic/quartic base constructions.

### 5. Rebuilding Figures and Manuscript
```bash
python3 paper/generate_figures.py
cd paper && tectonic -X compile Hilbert16_Quintic_52.tex
```

## License and Citation

Released under the [MIT License](LICENSE). See [`CITATION.cff`](CITATION.cff) for citation metadata.
