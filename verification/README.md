# Reproducing the finite checks

Use Python 3.10 or later. Each script uses only the standard library. Run the following from the root of the repository.

~~~sh
python3 -EB verification/check_cyclic.py
python3 -EB verification/finite_certificate.py
python3 -EB verification/check_lifts.py
python3 -EB verification/tiny_check.py
python3 -EB verification/check_local.py
python3 -EB verification/check_small_heights.py
python3 -EB lean-complete/verify_fifth.py
~~~

## Large primes

[check_cyclic.py](check_cyclic.py) uses rational arithmetic to check the margins and the five rows in Sections 2–3 of the [paper](../paper/strong_fermat.pdf). It also checks the signed pairs for the written cutoff $p=11$, $\lvert x\rvert<64$.

The formal estimate in Section 8 leaves a larger range. The next two programs check it by different methods.

- [finite_certificate.py](finite_certificate.py) regenerates both tables of short pairs and compares the entire region with [StrongFermat.lean](../lean-standalone/StrongFermat.lean) byte for byte. Pass `--print` to emit the generated Lean source on standard output. The Lean kernel checks the certificates again and the proof explains their sufficiency.
- [check_lifts.py](check_lifts.py) uses no tables. For every prime $q\le8192$ with $q\equiv1\bmod 2p$, it lifts the nonidentity $p$th roots of unity from modulo $q$ to modulo $q^p$. It tests every $1\le y<4096$ for each lift $r$ by measuring the distance of $ry$ from the nearest multiple of $q^p$. A distance below 4096 would produce a surviving signed numerator. Simultaneous negation handles negative denominators.

| $p$ | Primes $q$ | Lifts | Congruence tests | Survivors |
| --- | ---: | ---: | ---: | ---: |
| 11 | 103 | 1,030 | 4,217,850 | 0 |
| 13 | 82 | 984 | 4,029,480 | 0 |

## Five and seven

[tiny_check.py](tiny_check.py) checks the finite identities behind the units, pencils and leading rows of Sections 4–7. Its printed determinants include the row factors in the paper. In the order ramified, unit and zero, the triples are $(2,4,2)$ modulo five and $(6,6,5)$ modulo seven.

[check_local.py](check_local.py) provides a second check using cyclotomic arithmetic at working modulus $p^{42}$. It constructs the local roots and integrates in the coordinate $s=x/x_0-1$. It checks the full residue matrices using 72 synthetic inputs across three cases at depths two and three for both primes. These examples test the formulas. The uniform estimates, descent and construction of the points are mathematical arguments in the paper.

[check_small_heights.py](check_small_heights.py) checks the contradictions at both formal height cutoffs and the three auxiliary primes at seven. [verify_fifth.py](../lean-complete/verify_fifth.py) checks the three binary forms and all their residue tests with integer arithmetic. See the [certificate guide](../lean-complete/FifthCertificate.md).

The [complete Lean project](../lean-complete/) uses the upstream spectral theorem with its proof. The Lean proofs are independent of these Python checks.
