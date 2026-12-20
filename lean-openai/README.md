# The optional spectral bridge

This directory preserves the earlier implication from the spectral statement. See [lean-complete](../lean-complete/) for the proof using the spectral theorem itself.

## What was checked

[VerifiedSpectral.lean](VerifiedSpectral.lean) plugs the exact proposition `OAI.NumberTheory.Beal.Spectral.SpectralInequality` into the project’s arithmetic. The following three exported theorems passed a fresh, hash-checked build on Lean 4.35.0 and con-ron verification. See [the full transcript](verified.txt).

| Theorem in `StrongFermatBridge` | Inputs beyond the arithmetic conditions |
|---|---|
| `norm_ge_eleven_of_spectral` | Spectral inequality |
| `norm_form_of_spectral` | Spectral inequality, `SmallCase 5`, `SmallCase 7` |
| `power_difference_of_spectral` | Spectral inequality |

The joint export had 66,831 declarations in its dependency closure. The export auditor verified that all three named theorems had both proofs and types. The number includes Mathlib. It cannot be added to the standalone check count, since the closures overlap.

## Reproduce the conditional build

From this directory, using Elan with Lean v4.35.0 installed, Python 3.10+ and a prebuilt Mathlib v4.35.0 project, run

~~~sh
python3 -EB verify_bridge.py --packages ../lean-standalone/.lake/packages \
  --oai-lean /absolute/path/to/openai-math/lean --external
~~~

The local source folder must contain `OAI/` from [the pinned upstream revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). Omit `--oai-lean` to fetch the 41 selected sources. Remove `--external` if only Lean is available. The [checker](verify_bridge.py) creates a disposable tree and compiles source files after checking all [SHA-256 hashes](upstream41.json). Its temporary toolchain is 4.35.0. The recorded check used the offline input directory. No OpenAI compiled objects were reused.

The temporary port changes only three proof lines in two upstream files, after hash verification. In `Place/Defs.lean` two calls to `AddMonoid.fg_of_addGroup_fg` become `inferInstance`. In `Place/Value.lean` one call to `simp [WithZero.exp]` becomes `rw [WithZero.log_exp]`. No statement in these imported modules is changed.

## Why the exponent improved

OpenAI’s [formal guide](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) distinguishes its Lean route from the manuscripts. The paper’s Corollary 3.5 is used as a written theorem. The Lean proof here follows the formal spectral interface and cyclic deduction. These are separate routes with similar numerical behavior.

At multiplicity threshold 11, the degree-six interval score for endpoint $q$ is

$$
 \frac{2}{q-1}\left(\sqrt{q \cdot 120/121}\,
     \frac{(3/4)^{1/8}+12^{-1/8}}{2}-1\right).
$$

At $31/8$ it is approximately $0.461927$. At $3$ it is approximately $0.4641425$. The local [FermatBridge.lean](FermatBridge.lean) proves validity at $0.464$ and expense at most $2.861$ using the upstream interval tactic. The arithmetic gets $(6/5)(0.464-1/3)=98/625$ with logarithmic loss $(6/5)2.861=3.4332$. The numerical inequalities themselves are checked in Lean. No decimal approximation is supplied as a proof.

## Adaptations and license

[IntervalLocal.lean](IntervalLocal.lean) and [IntervalGlobal.lean](IntervalGlobal.lean) are local Apache-2.0 adaptations of OpenAI’s [FiberLocal](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberLocal.lean) and [FiberGlobal](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberGlobal.lean). They use a distinct `IntervalFiber` name and the six-point endpoint 3. The global module imports the local specialization. The numeric tests in FermatBridge adapt [FiberNumbers](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberNumbers.lean) and the exceptional-prime argument adapts [Rational.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Rational.lean#L53-L113). We use 41 upstream imports plus the local files, in place of the previous fixed specialization. This change is not a reduction in the depth of the external theorem. See [LICENSE.openai-math](LICENSE.openai-math).

## Scope of the build

This directory ships the three checked implications. The [upstream proof of the spectral theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean#L21-L35) has a larger set of dependencies and its own Lean toolchain. This check stops at its statement. The two small-prime geometric arguments also remain outside this build.

The [standalone project](../lean-standalone/) is the Lake project used for Comparator. This directory uses the Python driver above and can be skipped entirely when checking that project.
