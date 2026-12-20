# Lean verification of the Strong Fermat reductions

This is the original conditional development registered as Palomar entry 162, version 1. See [lean-complete](../lean-complete/) for the all-prime proof in v2.0.0.

[StrongFermat.lean](StrongFermat.lean) contains the entire arithmetic proof and both certificate tables. Its fourteen imports come from Mathlib. The [companion paper](../paper/strong_fermat.pdf) explains the mathematics in Sections 1–3 and compares the constants in Section 8.

## Build

Start here with [Elan](https://github.com/leanprover/elan) installed. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean v4.35.0 and [Mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

~~~sh
lake exe cache get
lake build
~~~

The default targets are `StrongFermat` and `Solution`. To rebuild just the original single-file development, use `lake build StrongFermat`. For a check independent of the project's compiled outputs, [verify.sh](verify.sh) compiles the source in a temporary directory, treats warnings as errors and accepts an optional path to a compatible prebuilt `.lake/packages` directory.

~~~sh
REPLAY=1 ./verify.sh
REPLAY=1 EXTERNAL=1 ./verify.sh
~~~

The second command also streams the proof of `StrongFermat.norm_from_rows` through the [export auditor](audit_export.py) and con-ron in verified mode. It requires Python 3 and the Lean export and verification tools on the path. The [standalone run](verified.txt) used a prebuilt dependency cache. Lean replay succeeded and con-ron accepted 34,513 declarations in this proof's dependency closure, including library declarations.

## What the four statements mean

[Challenge.lean](Challenge.lean) uses only standard Lean and Mathlib vocabulary. [Solution.lean](Solution.lean) supplies the proofs under the same names in the namespace `FermatNorm`.

| Declaration | Conclusion | Mathematical inputs beyond the arithmetic conditions |
| --- | --- | --- |
| `classify_ge_eleven_of_height` | All solutions of the polynomial equation for prime $p\ge11$ | Height inequality below |
| `classify_of_height_and_small_cases` | All solutions for prime $p>3$ | Height inequality and two ordered exclusions for $p=5,7$ |
| `power_difference_of_height` | A lower bound for the product of low-multiplicity primes for every integer $n\ge11$ | Height inequality |
| `exclude_bounded_eleven_thirteen` | No ordered solution for $p=11,13$ and $\lvert x\rvert<4096$ | None |

The classifications include signed inputs, the axes and **any** natural exponent $e$. They force $z=1$ and one of the eight pairs in Theorem 1.1. The ordered exclusions concern coprime integers satisfying $0<\lvert y\rvert<\lvert x\rvert$, $e \in \lbrace 0, 1 \rbrace$ and $x^p-y^p=(x-y)p^e z^p$. In the classification the change of variables is $x=u,\ y=-v$ followed by ordering the absolute values.

### The numerical hypothesis

Let $T,U,V$ be positive and pairwise coprime, with one the sum of the other two. Each prime divisor of $T$ occurs to order at least 11 and each prime divisor of $U$ to order at least 6. Let $M>0$ be divisible by every prime occurring to orders one through five in $V$. When $\log T\ge27$ and $\max(U,V)\le2T$, the assumed inequality is

$$
0.464\log T-\frac56\log M
\le \frac43\log 2 + \frac13\log T + 2.861.
$$

For a difference of powers take $T=\lvert x\rvert^n$, $U=\lvert y\rvert^n$, $V=\lvert x^n-y^n\rvert$ and $M$ the product of the specified primes. The logarithmic exponent comes from $(6/5)(0.464-1/3)=98/625$. The Lean deduction gives a loss of $(6/5)2.861=3.4332$. The written estimate has loss $1.14$.

The [optional spectral derivation](../lean-openai/README.md) derives this hypothesis from a formal spectral statement. In the main file, `StrongFermat.norm_from_rows` also replaces the two small-prime exclusions by explicit rank and local approximation hypotheses. The geometric proofs and the norm interpretation are in the paper. Neither additional result is among the four compared statements.

### The unconditional calculation

At eleven and thirteen the file checks 2,014 short pairs by kernel reduction with `decide +kernel`. The formal proof justifies the reduction to this table. The [Python generator](../verification/finite_certificate.py) is an optional way to reconstruct the data. A successful build has no dependency on its output or on the separate spectral directory.

## Comparator and Palomar

The two modules are built separately. Run `lake build Challenge Solution` to inspect both. The four intentional `sorry` statements in the Challenge produce four warnings. The Solution has no import of the Challenge and no proof holes. The axiom reports for its four declarations list only `propext`, `Classical.choice` and `Quot.sound`. The numerical and geometric hypotheses are ordinary theorem arguments and remain visible in the types.

| [Submission field](https://palomar-registry.org/how-to-submit) | Value |
| --- | --- |
| Repository | `gdroguski/strong-fermat` |
| Commit | Full 40-character SHA of the public revision containing these files |
| Project path | `lean-standalone` |
| Comparator configuration | [`lean-standalone/comparator.json`](comparator.json) |
| Formalization metadata | [`lean-standalone/formalization.yaml`](formalization.yaml) |
| License | [Root Apache 2.0 license](../LICENSE) |

The manual [Palomar Mechanical Preflight](../.github/workflows/palomar-preflight.yml) invokes the pinned reusable workflow on the selected GitHub revision ([official Palomar Registry record `PALOMAR-2026-12-19-000162`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000162&version=1), [`PalomarSubmission` verification run `#50036619285`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50036619285), and [passing preflight run `#49624417597` at `eacf2e1`](https://github.com/gdroguski/strong-fermat/actions/runs/49624417597): `Comparator`, `con-ron` on 29,939 declarations, and `nanoda`).

For a **trusted local checkout only** on macOS, the [comparison script](compare-local.sh) exports the four targets, audits the proof records, runs con-ron and compares the fresh exports. It requires the Lean 4.35 verification tools and Python 3. The explicit option acknowledges that Comparator's Linux sandbox is unavailable here. Never use this mode on untrusted code.

~~~sh
./compare-local.sh --trusted-local
~~~

In the [local comparison](comparison.txt), the Lean and NanoDa kernels accepted the Solution. Con-ron verified 29,939 declarations in the joint dependency closure. The closure overlaps the single-file check, so these counts cannot be added. Hosted Palomar verification requires its own run.
