# H(5) >= 52 — An Explicit Rational Planar Quintic Vector Field with Fifty-Two Hyperbolic Limit Cycles

[**Read the preprint (PDF)**](paper/Hilbert16_Quintic_52.pdf) · [LaTeX source](paper/Hilbert16_Quintic_52.tex) · [Exact rational field (40 monomials)](data/field_rational_h5.tsv) · [52 strips](data/strips_h5.tsv) · [1,326 disjoint pairs](data/strip_pairs_h5.tsv) · [Lean 4.36.0 proof](lean/) · [Python 3 verifier](verifier/verify_h5_52.py)

**Ivan Bešević** (Independent Researcher · [ORCID 0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)) · December 2026

This repository contains the explicit construction, exact rational certificate data, zero-dependency Python 3 verifier, self-contained **Lean 4.36.0** kernel proof, and publication manuscript establishing the new certified lower bound

$$H(5) \ge 52$$

for the second part of Hilbert's 16th problem in degree five, realized by a **single explicit planar polynomial vector field $(f, g) \in \mathbb{Q}[x, y]^2$ of exact degree $5$** possessing at least **52 strictly hyperbolic, pairwise-disjoint limit cycles** (**26 attracting** and **26 repelling**).

## Record Progression

| Degree $d$ | Benchmark | Field | Certified Lower Bound | Gain vs. Classical Record |
| :---: | :--- | :---: | :---: | :--- |
| $2$ | Chen–Wang (1979); Shi (1980) | $\mathbb{R}$ | $4$ | — |
| $3$ | Li–Liu–Yang (2009) | $\mathbb{R}$ | $13$ | — |
| $3$ | Gerko (2026); Bešević (2026) | $\mathbb{Q}$ | $30$ | $+17$ ($+130.8\%$) |
| $4$ | Prohens–Torregrosa (2019) | $\mathbb{R}$ | $28$ | — |
| $4$ | Bešević (`hilbert16-quartic-40`, DOI `10.5281/zenodo.25148325`) | $\mathbb{Q}$ | $40$ | $+12$ ($+42.9\%$) |
| $5$ | Li–Liu–Yang (2009) | $\mathbb{R}$ | $37$ | — |
| **$5$** | **This work (`hilbert16-quintic-52`)** | **$\mathbb{Q}$** | **$52$ (`30 + 22`)** | **$+15$ ($+40.5\%$ vs. $37$); $+12$ vs. $H(4)\ge 40$** |

## The Explicit Rational Quintic Vector Field

Let $H(w) = H_2(w) + H_3(w) - Q_4(w)$ and $\Psi(w) = C/2 + (Lx + Ny)/3 + D_2(w)/4$ be the certified quartic Hamiltonian and quadratic radial potential of the fixed-scale cubic base system (`data/params_cubic30.txt`), let $r_d \in \mathbb{Q}$ be the 220-digit rational approximation to $\sqrt{d}$ (`data/witness_h5.tsv`, satisfying $1/5 < r_d < 1/4$ and $0 < d - r_d^2 < 10^{-220}$), and define the rational linear map $U_r(x, y) = (r_d x, y - p x)$.

With homogeneous harmonic polynomials $P_5, P_6, B_3, B_4 \in \mathbb{Q}[z_1, z_2]$ of degrees $5, 6, 3, 4$ (`data/remote_h5.txt`) and scale parameters $\delta = 10^{-240}$, $\varepsilon = 10^{-120}$, define
$$K_{\delta, r}(w) = H(w) + \delta P_5(U_r w) + \delta^2 P_6(U_r w), \qquad R_{\delta, r}(w) = \Psi(w) + \frac{\delta}{4} B_3(U_r w) + \frac{\delta^2}{5} B_4(U_r w).$$
The explicit rational quintic vector field is
$$\dot{x} = f(x, y) = -\partial_y K_{\delta, r}(x, y) + \varepsilon x R_{\delta, r}(x, y), \qquad \dot{y} = g(x, y) = \partial_x K_{\delta, r}(x, y) + \varepsilon y R_{\delta, r}(x, y).$$

- **Exact degree 5 over $\mathbb{Q}$**: `40` nonzero rational monomials (`20` in $f$, `20` in $g$, `12` degree-5 terms) recorded in exact numerator/denominator form in [`data/field_rational_h5.tsv`](data/field_rational_h5.tsv).
- **Scale 1 (Fixed bounded scale, 30 cycles)**: Preserves all `30` hyperbolic limit cycles (`15` attracting, `15` repelling) across five disjoint period-annulus families (`10 + 12 + 5 + 2 + 1 = 30`).
- **Scale 2 (Remote scale $|w| \sim \delta^{-1} = 10^{240}$, 22 cycles)**: Realizes `22` concentric strictly alternating hyperbolic limit cycles (`11` attracting, `11` repelling) centered at the rational Chebyshev nodes on $[1.01, 5.99]$ (`data/roots_h5.txt`), with minimum face flux $\ge 1.491 \times 10^{-48}$, minimum strip-wide hyperbolicity factor $\ge 6.634 \times 10^{-48}$, and total ODE transfer error $< 10^{-110}$.
- **Global disjointness**: All $\binom{52}{2} = 1{,}326$ pairs (`435` fixed–fixed + `231` remote–remote + `660` cross-scale) are strictly separated (`data/strip_pairs_h5.tsv`).

## Repository Structure

```text
hilbert16-quintic-52/
├── data/
│   ├── field_rational_h5.tsv     # 40 exact rational monomials of (f, g) in Q[x, y]^2
│   ├── witness_h5.tsv            # delta, eta, epsilon, d, and 220-digit rational r_d
│   ├── params_cubic30.txt        # 13 exact 90-digit base cubic parameters
│   ├── remote_h5.txt             # 23 exact 95-digit remote quintic parameters (P5, P6, B3, B4, h)
│   ├── roots_h5.txt              # 22 remote Chebyshev strip centers (x 100)
│   ├── taylor_h5.tsv             # 309 certified Lagrange Taylor enclosures (UNIT = 10^80)
│   ├── strips_h5.tsv             # All 52 certified annular strips
│   └── strip_pairs_h5.tsv        # All 1,326 pairwise-disjoint strip separation certificates
├── lean/                         # Self-contained Lean 4.36.0 kernel verification project
│   ├── lean-toolchain            # leanprover/lean4:v4.36.0
│   ├── lakefile.toml
│   ├── Input.lean
│   ├── FixedData.lean
│   ├── RationalData.lean
│   ├── RationalField.lean        # WitnessRational.coefficients
│   ├── Slope.lean                # Remote.tail, Remote.allRemoteSlopes
│   ├── QuinticRecord.lean        # fixedOrderedSigns, fixedTotal, remoteOrdering, recordH5
│   └── Audit.lean                # #print axioms audit
├── verifier/
│   └── verify_h5_52.py           # Zero-dependency Python 3 stdlib verifier (< 0.1 s)
├── paper/
│   ├── Hilbert16_Quintic_52.tex  # Publication-grade AMS LaTeX manuscript
│   ├── Hilbert16_Quintic_52.pdf  # Compiled 16-page PDF
│   ├── generate_figures.py       # Reproducible quantitative figure generator
│   └── figures/                  # 3 quantitative mathematical vector PDF figures
├── .github/workflows/ci.yml      # Parallel CI: Lean 4 kernel + Python verifier + Tectonic LaTeX
├── CITATION.cff
└── LICENSE                       # MIT License
```

## Quick Verification

### 1. Standalone Python 3 Verifier (Zero External Dependencies, < 0.1 s)

```bash
python3 verifier/verify_h5_52.py
```

Independently reconstructs $(f, g) \in \mathbb{Q}[x, y]^2$ via exact `fractions.Fraction` polynomial arithmetic, confirms bit-for-bit equality with `data/field_rational_h5.tsv`, verifies the exact Euler angular and degree-4 divergence identities, checks all `52` strips and `1,326` pairwise separations, verifies all `309` Taylor rows and `22` translated remote strips in exact integer arithmetic, and checks data-to-Lean binding.

### 2. Self-Contained Lean 4.36.0 Kernel Proof (~12 s)

```bash
cd lean
lake build
lake env lean Audit.lean
```

Expected axiom output (zero `sorry`, zero `native_decide`, zero custom axioms):

```text
'WitnessRational.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'Remote.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Remote.allRemoteSlopes' depends on axioms: [propext]
'QuinticRecord.fixedOrderedSigns' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuinticRecord.fixedTotal' does not depend on any axioms
'QuinticRecord.remoteOrdering' does not depend on any axioms
'QuinticRecord.recordH5' does not depend on any axioms
```

### 3. Rebuilding Figures and Manuscript

```bash
python3 paper/generate_figures.py
cd paper && tectonic -X compile Hilbert16_Quintic_52.tex
```

## License and Citation

Released under the [MIT License](LICENSE). See [`CITATION.cff`](CITATION.cff) for citation metadata.
