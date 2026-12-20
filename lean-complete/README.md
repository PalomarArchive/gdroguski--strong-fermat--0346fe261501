# Complete Lean proof of Strong Fermat

[Challenge](Challenge.lean) · [Solution](AllPrimes.lean) · [Theorem types](statements.txt) · [Axiom reports](theorem-checks.txt) · [Paper](../paper/strong_fermat.pdf)

The two comparison targets are `StrongFermat.polynomial` and `StrongFermat.ideal`. The first classifies the homogeneous norm equation on **all coprime signed inputs**, with an arbitrary nonnegative exponent. The second derives the same list of eight pairs from the cyclotomic ideal identity, without a principality assumption. The sum in the polynomial also covers the case where the quotient would be undefined.

The only proof axioms are propositional extensionality, classical choice and quotient soundness. The two deliberate placeholders in the separate statement file let Comparator check the types against a Mathlib-only challenge. The proof never imports that file.

## How the proof fits together

1. **Integral ideals.** [NormTransfer](NormTransfer.lean) identifies the norm of the cyclotomic linear form with the homogeneous polynomial and converts the ideal identity to the integer equation.
2. **Primes from eleven onward.** [HeightResolved](HeightResolved.lean) applies the proved [spectral inequality](OAI/NumberTheory/Beal/SpectralBound/Inequality.lean), [cyclic specialization](inputs/strong-fermat/lean-openai/FermatBridge.lean) and [arithmetic reduction](inputs/strong-fermat/lean-standalone/StrongFermat.lean). Congruence certificates at eleven and thirteen complete the proof. For the separate low-multiplicity bound this gives loss 3.4332. The sharper loss 1.14 belongs to the written argument in §§2–3.
3. **Common small-prime descent.** [SmallPID](SmallPID.lean), [Descent](Descent.lean), [Kummer](Kummer.lean), [Centers](Centers.lean) and [PowerCases](PowerCases.lean) give global power equations and force the square of the prime to divide a nonzero coordinate, sum, or difference.
4. **Seven.** [SevenUpper](SevenUpper.lean) proves that a counterexample has largest coordinate below $2^{20}$. [SevenLower](SevenLower.lean) forces the same nonzero displacement to be divisible by $49\cdot29\cdot43\cdot71=4{,}338{,}313$, exceeding its upper bound $2^{21}$.
5. **Five.** [BoundedFive](BoundedFive.lean) gives a ceiling of $2^{123}$. [Three polynomial certificates](FifthCertificate.md) then exclude every case. The [plain](FifthEvalPlain.lean), [plus](FifthEvalPlus.lean) and [minus](FifthEvalMinus.lean) proofs combine 506, 420 and 420 prime rows respectively. Each row uses kernel reduction. [KernelBook](KernelBook.lean) checks that the intervals cover the entire list and proves the size, coprimality and nonvanishing conditions.
6. **Assembly.** [FifthClosure](FifthClosure.lean) and [FifthReduction](FifthReduction.lean) connect the precise data to the original equation. [AllPrimes](AllPrimes.lean) discharges all three tests and proves the two targets.

The [separate geometric assembly](Assembly.lean) records partial formal work on the Jacobian argument. Neither of the two targets depends on that conditional route. The formal proof in §8 uses the spectral theorem at every prime.

## Reproduction

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib](lake-manifest.json). Use Elan, Git and Python 3.10 or later. Run inside this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

For a proof-only Lake build use `lake build AllPrimes`. To compile the independent statement use `lake build Challenge`. An ordinary build of the Challenge warns about its two placeholders. Those declarations do not occur in the solution. A fresh checkout contains no compiled project artifacts. The full proof is CPU- and memory-intensive. The verification script defaults to four Lake threads and accepts `JOBS` to adjust concurrency.

The script checks the upstream source manifest, the original certificate data and their generated Lean encodings. It builds with Lake and checks every printed axiom report against the standard set. The integer checker and negative controls are independent of Lean.

~~~sh
python3 -EB verify_fifth.py
python3 -EB negative_controls.py
python3 -EB encode_fifth.py --check
python3 -EB generate_kernel.py --check
~~~

[replay_kernel.py](replay_kernel.py) exports proofs and uses LeanChecker. It can replay the reduction, each certificate and the final assembly separately. The optional single-stream run can take substantially longer.

~~~sh
python3 -EB replay_kernel.py
python3 -EB replay_kernel.py monolithic
~~~

For the independent con-ron checks listed in [verify.sh](verify.sh), run `EXTERNAL=1 bash verify.sh`. These include the mathematical reduction to the three finite statements. The finite proofs themselves are checked by Lean. The local scripts do not confer registry verification.

## Source and attribution

This directory contains the substantive development. The [comparison configuration](comparator.json) identifies the two proof declarations in AllPrimes. The [provenance and scope](formalization.yaml) describe the source mathematics and the roles of the author and AI tools.

- The [OAI tree](OAI/) contains 807 modules from [openai/math at d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), under the [upstream Apache 2.0 license](inputs/upstream/LICENSE). Thirteen modules have [compatibility edits](compatibility.patch) for this Lean and Mathlib revision. For those files the original bytes are also retained in [inputs/upstream](inputs/upstream/).
- [provenance.py](provenance.py) reconstructs the upstream Git objects from [git-trees.json](git-trees.json), verifies all hashes in [upstream.json](upstream.json) and checks that every Lake source equals its pinned original with exactly the listed port applied.
- [inputs/strong-fermat](inputs/strong-fermat/) preserves the original arithmetic and spectral-bridge sources. The [earlier Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000162&version=1) covers four declarations in the standalone package.
- [SelectiveLocal](SelectiveLocal.lean) and [SelectiveGlobal](SelectiveGlobal.lean) adapt the cyclic estimates of the upstream Beal development. The new small-prime arguments and all-prime assembly are described in §8 of the manuscript.
