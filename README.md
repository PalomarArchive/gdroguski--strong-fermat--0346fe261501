# The Strong Fermat Equation via Cyclic Heights and Two Jacobians

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25251517-007ec6)](https://doi.org/10.5281/zenodo.25251517) [![ORCID](https://img.shields.io/badge/ORCID-0009--0005--8544--3373-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0005-8544-3373) [![Palomar Registry](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000162.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000162&version=1)

**Author:** Grzegorz Roguski ([ORCID `0009-0005-8544-3373`](https://orcid.org/0009-0005-8544-3373) · `g.d.roguski@gmail.com`)  
**Paper:** [`paper/strong_fermat.pdf`](paper/strong_fermat.pdf) ([LaTeX source](paper/strong_fermat.tex)) · [Zenodo `v1.0.1` (`10.5281/zenodo.25251711`)](https://doi.org/10.5281/zenodo.25251711)  
**Lean 4 Formalizations:** [`lean-standalone/`](lean-standalone/) (self-contained `Mathlib` `v4.35.0` package · [Palomar Registry `PALOMAR-2026-12-19-000162`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000162&version=1) · [dual-kernel + `Comparator` run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50036619285) · [repo CI run](https://github.com/gdroguski/strong-fermat/actions/runs/49624417597)) · [`lean-openai/`](lean-openai/) (`openai/math` spectral bridge) · [`verification/`](verification/) (reproducible Python checks)

---

## Overview

The **Strong Fermat Conjecture** of [Gras and Quême (Conjecture 2.4)](https://doi.org/10.5802/pmb.a-146) (also referred to in the literature as the **Strong Fermat problem** or **Strong Fermat theorem**) asks when the principal cyclotomic ideal $(u + v\zeta_p)$ in $\mathbb{Z}[\zeta_p]$ ($\zeta_p$ a primitive $p$-th root of unity, $p \gt 3$ prime) can equal $\mathfrak{p}^e \mathfrak{a}^p$ for coprime integers $u, v$, a nonnegative integer $e$, and an integral ideal $\mathfrak{a}$. Taking ideal norms reduces the problem to classifying coprime signed integers $u, v \in \mathbb{Z}$, $z \in \mathbb{Z}$, and $e \in \mathbb{Z}_{\ge 0}$ satisfying the homogeneous norm equation

$$\Phi_p(u, -v) = \sum_{i=0}^{p-1} u^i (-v)^{p-1-i} = p^e z^p.$$

Theorem 1.1 of the manuscript proposes a conditional resolution of the Strong Fermat Conjecture for every prime $p \gt 3$, forcing $z = 1$ and the eight trivial pairs $(u, v) \in \lbrace (\pm 1, 0), (0, \pm 1), (1, 1), (-1, -1) \rbrace$ at $e = 0$ and $\lbrace (1, -1), (-1, 1) \rbrace$ at $e = 1$ ([Bartolomé and Mihăilescu](https://arxiv.org/abs/2108.08572v4) previously announced a proof; our argument is independent of their splitting assertion, as discussed in §1):

1. **Primes $p \ge 11$ via cyclic spectral heights (§§2–3):** A sixth-root construction applied to [OpenAI's spectral height inequality, Corollary 3.5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) bounds from below the product $R_n$ of distinct primes dividing $x^n - y^n$ with multiplicity $1$ through $5$ for every integer $n \ge 11$. In $x^p - y^p = (x - y)p^e z^p$, every such prime divides $x - y$, excluding $p \ge 13$ directly and leaving five congruence checks modulo $23^4$ at $p = 11$.
2. **Primes $p = 5$ and $p = 7$ via cyclotomic descent and two Jacobians (§§4–7):** Without any spectral hypothesis, $(1 - \rho)$-descent on $C : y^2 = x^p + \delta^2$ over $K = \mathbb{Q}(\zeta_p)$ gives $\mathrm{rank}_{\mathcal{O}_K} \mathrm{Jac}(C)(K) \le g - 1$, whereas $p$-adic abelian logarithms produce $g$ linearly independent twisted rows ($g = 2$ at $p = 5$ and $g = 3$ at $p = 7$).
3. **Lean 4 formal reductions & unconditional finite exclusions (§8):** The standalone Lean 4.35.0 package verifies three conditional arithmetic reductions together with an unconditional kernel-checked exclusion for $p \in \lbrace 11, 13 \rbrace$ and $0 \lt \lvert y\rvert \lt \lvert x\rvert \lt 4096$, while keeping every analytic and geometric premise completely explicit in the theorem types. The full argument still includes written mathematics (the ideal norm identification, the proof of the spectral inequality, and the geometric descent and local integration at $p = 5, 7$).

---

## Summary of Main Results

| Reference | Result | External Input | Lean 4 Status |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1 ($p \ge 11$)** (§§1–3, §8) | **Polynomial Strong Fermat for $p \ge 11$:** Complete classification of coprime signed pairs $(u, v) \in \mathbb{Z}^2$, $z \in \mathbb{Z}$, and arbitrary $e \in \mathbb{N}$ satisfying $\Phi_p(u,-v) = p^e z^p$ ($z = 1$ and the $8$ pairs). | Additive-triple height inequality (§2 / §8, from OpenAI spectral inequality) | **Proved in `Solution.lean`** (`0` `sorry`, conditional on §8 height premise) |
| **Theorem 1.1 ($p \gt 3$)** (§§1–7, §8) | **Polynomial Strong Fermat for all primes $p \gt 3$:** Combines the $p \ge 11$ reduction with the ordered exclusions at $p = 5$ and $p = 7$. | Height inequality ($p \ge 11$) + written cyclotomic descent & Jacobian logarithms ($p = 5, 7$) | **Proved in `Solution.lean`** (`0` `sorry`; `StrongFermat.lean` also reduces $p = 5, 7$ to rank & local-row premises) |
| **Corollary 3.1** (§3, §8) | **Low-multiplicity prime product in $x^n - y^n$:** For coprime $0 \lt \lvert y\rvert \lt \lvert x\rvert$ and every integer $n \ge 11$, $\log R_n \ge \frac{98n}{625}\log\lvert x\rvert - \frac{8}{5}\log 2 - C$. | Additive-triple height inequality ($C = 1.14$ in §3; $C = 3.4332$ in §8) | **Proved in `Solution.lean`** (`0` `sorry`, proved for all $n \ge 11$ with $C = 3.4332$) |
| **Section 8 Certificates** (§8) | **Bounded unconditional exclusion at $p \in \lbrace 11, 13 \rbrace$:** Excludes coprime signed solutions to $x^p - y^p = (x-y)p^e z^p$ with $0 \lt \lvert y\rvert \lt \lvert x\rvert \lt 4096$ and $e \in \lbrace 0, 1 \rbrace$. | **None (Unconditional)** | **Full unconditional proof** (`0` `sorry`, `2,014` short pairs checked via `decide +kernel`) |
| **Spectral Bridge** (§8, `lean-openai/`) | **Formal spectral-to-height reduction:** Specializes cyclic height estimates at interval endpoint $3$ to derive the §8 numerical premise ($0.464$, expense $2.861$). | Upstream `SpectralInequality` (`openai/math` @ `d8a83e95`) | **Verified on Lean 4.35.0 + `con-ron`** (`0` `sorry`, `66,831`-declaration closure) |

### Why the Manuscript and Formal Cutoffs Differ ($C = 1.14$ vs. $C = 3.4332$)

For coprime signed integers with $0 < |y| < |x|$, let $R_n = \prod_{1 \le v_q(x^n - y^n) \le 5} q$. Both the manuscript (§§2–3) and the formal reduction (§8) establish

$$\log R_n \ge \frac{98n}{625}\log|x| - \frac{8}{5}\log 2 - C, \qquad n \ge 11,$$

with leading exponent $\frac{6}{5}\left(\frac{58}{125} - \frac{1}{3}\right) = \frac{98}{625}$:

* **Manuscript route (§§2–3, $C = 1.14$):** Uses the single-point spectral inequality ([Corollary 3.5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)) with the $3$-adic $\frac{1}{2}\log 3$ refinement (§2.6), immediately excluding $p \ge 13$ and bounding $p = 11$ to $|x| < 64$ ($q = 23$, five linear congruences modulo $23^4$).
* **Formal route (§8, $C = 3.4332$):** Uses the additive-triple inequality at $\log T \ge 27$ with expense $2.861$ (derived in [`lean-openai/`](lean-openai/) from `Spectral.SpectralInequality` at endpoint $3$), which excludes $p \ge 17$ and $\lvert x\rvert \ge 4096$ for $p \in \lbrace 11, 13 \rbrace$; [`StrongFermat.lean`](lean-standalone/StrongFermat.lean) closes the entire remaining range $\lvert x\rvert \lt 4096$ at $p = 11, 13$ unconditionally inside the Lean kernel.

---

## Repository Layout

```text
strong-fermat/
├── paper/
│   ├── strong_fermat.pdf               # Typeset manuscript
│   └── strong_fermat.tex               # Self-contained AMS-LaTeX source
├── lean-standalone/                    # Self-contained Lean 4.35.0 + pure Mathlib package (Palomar-ready)
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Lake configuration (Mathlib v4.35.0 only)
│   ├── lake-manifest.json              # Pinned canonical Mathlib revision (56a005855e)
│   ├── Challenge.lean                  # Four pure-Mathlib target statements
│   ├── Solution.lean                   # Comparator-matched proof assembly (0 sorry)
│   ├── StrongFermat.lean               # 2,589 lines: arithmetic reductions, rank contradiction & certificates
│   ├── comparator.json                 # Comparator & nanoda configuration
│   ├── formalization.yaml              # Palomar formalization metadata (v0.4)
│   └── README.md                       # Detailed build, replay & verification guide
├── lean-openai/                        # Optional Lean 4.35.0 bridge from openai/math @ d8a83e95
│   ├── VerifiedSpectral.lean           # Connects Spectral.SpectralInequality to StrongFermat
│   ├── FermatBridge.lean               # Endpoint-3 numerical interval bounds (0.464, 2.861)
│   ├── IntervalLocal.lean              # Local cyclic specialization at endpoint 3
│   ├── IntervalGlobal.lean             # Global cyclic height assembly
│   ├── verify_bridge.py                # SHA-256 checked disposable build & con-ron driver
│   └── LICENSE.openai-math             # Upstream Apache-2.0 attribution
├── verification/                       # Standalone Python checks of constants, lifts & matrices
│   ├── check_cyclic.py                 # Flag constants, height margins & mod 23^4 table
│   ├── check_lifts.py                  # Exhaustive Hensel lift checks for p = 11, 13
│   ├── check_local.py                  # Truncated unit expansions & direct abscissa integrals (p = 5, 7)
│   ├── tiny_check.py                   # Unit & RAM/UNIT/ZERO residue determinants at p = 5, 7
│   └── finite_certificate.py           # Optional generator for the 2,014 Lean congruence certificates
├── CITATION.cff                        # Machine-readable citation metadata (Zenodo + ORCID)
└── LICENSE                             # Apache License 2.0
```

### Why Two Lean Directories?

* **[`lean-standalone/`](lean-standalone/) (Recommended for inspection, fast verification, and Palomar):** Imports **only** canonical `Mathlib` (`v4.35.0`) with zero external repository or Python build dependencies. [`Challenge.lean`](lean-standalone/Challenge.lean) states the four target theorems purely in `Mathlib` vocabulary, and [`Solution.lean`](lean-standalone/Solution.lean) proves them from [`StrongFermat.lean`](lean-standalone/StrongFermat.lean).
* **[`lean-openai/`](lean-openai/) (Optional spectral bridge):** Fetches/verifies 41 SHA-256-pinned source files from [`openai/math`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) on Lean `4.35.0` and derives the explicit §8 additive-triple height premise directly from `OAI.NumberTheory.Beal.Spectral.SpectralInequality` (stopping at the statement of that upstream theorem).

---

## Key Lean Declarations

### 1. [`lean-standalone/Challenge.lean`](lean-standalone/Challenge.lean) & [`lean-standalone/Solution.lean`](lean-standalone/Solution.lean)
* `FermatNorm.classify_ge_eleven_of_height` — Complete signed primitive classification of $\Phi_p(u,-v) = p^e z^p$ for primes $p \ge 11$ from the §8 additive-triple height inequality.
* `FermatNorm.classify_of_height_and_small_cases` — Complete classification for every prime $p > 3$ from the height inequality and the ordered exclusions at $p = 5, 7$.
* `FermatNorm.power_difference_of_height` — Uniform bound $\frac{98n}{625}\log|x| \le \log R_n + \frac{8}{5}\log 2 + 3.4332$ for all coprime $0 < |y| < |x|$ and every integer $n \ge 11$.
* `FermatNorm.exclude_bounded_eleven_thirteen` — Unconditional proof that $x^p - y^p \ne (x - y)p^e z^p$ for $p \in \lbrace 11, 13 \rbrace$, $e \le 1$, coprime $0 \lt \lvert y\rvert \lt \lvert x\rvert \lt 4096$.

### 2. [`lean-standalone/StrongFermat.lean`](lean-standalone/StrongFermat.lean)
* `StrongFermat.low_prime_dvd_lt` & `power_difference` — Divisibility of low-multiplicity primes into $x - y$ and deduction of the uniform $98n/625$ radical bound across all signs and parities.
* `StrongFermat.no_large`, `residual` & `finite_check` — Exclusion of $p \ge 17$ and $|x| \ge 4096$, plus kernel-checked congruence certificate verification (`decide +kernel`) over `2,014` short pairs at $p = 11, 13$.
* `StrongFermat.ramification_le_one`, `norm_ge_eleven` & `norm_form` — $p$-adic valuation bound $e \le 1$, axis/diagonal classification, and reduction of $\Phi_p(u,-v) = p^e z^p$ to ordered power differences.
* `StrongFermat.SmallResidues.rank_approx_five`, `rank_approx_seven`, `small_of_rows` & `norm_from_rows` — Formal linear-algebraic contradiction between $\dim_K W_b < g$ (`RankUpper`) and the Vandermonde reductions of the $p$-adic local rows (`LocalRows`) at $p = 5$ ($g = 2$) and $p = 7$ ($g = 3$).

### 3. [`lean-openai/VerifiedSpectral.lean`](lean-openai/VerifiedSpectral.lean) & [`lean-openai/FermatBridge.lean`](lean-openai/FermatBridge.lean)
* `StrongFermatBridge.norm_ge_eleven_of_spectral`, `norm_form_of_spectral` & `power_difference_of_spectral` — End-to-end conditional theorems taking `OAI.NumberTheory.Beal.Spectral.SpectralInequality` directly.

---

## Reproducing the Verification

### Standalone Lean 4.35.0 Package (`lean-standalone/`)
Requires [`elan`](https://github.com/leanprover/elan):
```bash
cd lean-standalone
lake exe cache get
lake build
```
Every theorem uses only the standard axioms `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`). See [`lean-standalone/README.md`](lean-standalone/README.md) for clean proof replay (`REPLAY=1 ./verify.sh`, transcript in [`verified.txt`](lean-standalone/verified.txt)) and local kernel comparison ([`comparison.txt`](lean-standalone/comparison.txt)). Public sandboxed verification checking [`Challenge.lean`](lean-standalone/Challenge.lean) against [`Solution.lean`](lean-standalone/Solution.lean) with `Comparator` (`bubblewrap v0.12.0`) and the independent Lean kernels `con-ron` (`29,939` declarations) and `nanoda` (at commit `eacf2e1`) is available at:
* **Official Palomar Registry record:** [`PALOMAR-2026-12-19-000162`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000162&version=1) ([canonical JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000162-v1.json) · [`PalomarSubmission` verification run `#50036619285`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50036619285))
* **Repository preflight workflow run:** [`gdroguski/strong-fermat` run `#49624417597`](https://github.com/gdroguski/strong-fermat/actions/runs/49624417597)

### Optional `openai/math` Spectral Bridge (`lean-openai/`)
With Lean `4.35.0`, Python 3.10+, and the prebuilt `Mathlib` packages from `lean-standalone/`:
```bash
cd lean-openai
python3 -EB verify_bridge.py --packages ../lean-standalone/.lake/packages
```
See [`lean-openai/README.md`](lean-openai/README.md) and [`lean-openai/verified.txt`](lean-openai/verified.txt) for offline source flags and `con-ron` verification (`66,831` declarations).

### Compiling the Paper (`paper/`) & Running Python Checks (`verification/`)
```bash
tectonic -X compile paper/strong_fermat.tex
python3 -EB verification/check_cyclic.py
python3 -EB verification/check_lifts.py
python3 -EB verification/check_local.py
python3 -EB verification/tiny_check.py
```

---

## Citation

The BibTeX entry below cites the archived `v1.0.1` release ([`CITATION.cff`](CITATION.cff) also records the version-independent Concept DOI [`10.5281/zenodo.25251517`](https://doi.org/10.5281/zenodo.25251517)):

```bibtex
@misc{roguski2026strongfermat,
  author       = {Roguski, Grzegorz},
  title        = {The {S}trong {F}ermat equation via cyclic heights and two {J}acobians},
  version      = {v1.0.1},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25251711},
  url          = {https://doi.org/10.5281/zenodo.25251711}
}
```

---

## License & Attribution

Licensed under the [Apache License 2.0](LICENSE). [`lean-openai/`](lean-openai/README.md) adapts cyclic height specializations from [`openai/math`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) (`Apache-2.0`, see [`LICENSE.openai-math`](lean-openai/LICENSE.openai-math)). This work was developed with substantial AI assistance from OpenAI Codex and Google Gemini in mathematical exploration, writing, formalization, and review; [`lean-standalone/formalization.yaml`](lean-standalone/formalization.yaml) records full provenance metadata, and independent specialist review is welcome.
