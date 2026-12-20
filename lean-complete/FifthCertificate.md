# How the fifth-power certificate works

**The computation checks three fixed polynomials.** A putative solution would give a nonzero integer value of one of them. The local tests force that value to be divisible by an integer larger than its absolute value. This excludes every height below the proved ceiling in one argument.

The proof is in [FifthClosure](FifthClosure.lean), [FifthProof](FifthProof.lean) and [FifthReduction](FifthReduction.lean). The [all-prime theorem](AllPrimes.lean) discharges three Boolean equalities using ordinary Lean kernel reduction. The [replay script](replay_kernel.py) can check the implication from those precise, closed equalities and then the three equalities themselves. A [second implementation](verify_fifth.py) checks the arithmetic with Python integers.

## 1. The height ceiling

Use coprime signed integers with $0<|y|<|x|=X$ after normalization. Write
$$
\Phi_5(x,y)=5^e z^5,\qquad e\in\{0,1\}.
$$
For a primitive fifth root $r$, put
$$
A(r)=\frac{x-yr}{(1-r)^e},\qquad B(r)=(1+r^4)(1+r)^e A(r^2).
$$
Then $A(r)-B(r)=-r^4(1+r+r^2)^e A(r^3)$ and the product of the four $A$'s equals $z^5$. Away from 5, at most one of the four can have positive valuation at any fixed place. It then accounts for the entire valuation of $z^5$. The valuation of $z$ at 5 is zero.

[FiveLocal](FiveLocal.lean) proves a loss at five of only $3/4$ via $(1-r)^4(1+r)^2=5r^3$. [FiveArch](FiveArch.lean) compares the conjugate norms, obtaining
$$
\log(\sqrt{|A|}+\sqrt{|B|})\le\log(2.95)+\tfrac18\log |z|^5 .
$$
Once the right side is at least 9, [FiveGlobal](FiveGlobal.lean) applies the proved spectral inequality to the four conjugate ratios and gives
$$
\frac{0.5675}{4}\log |z|^5-\frac34\log 5
\le\log(2.95)+\frac18\log|z|^5+3.406.
$$
Since $X^4\le16 |z|^5$, any $X\ge2^{123}$ meets the size requirement and contradicts this inequality. [FiveUpper](FiveUpper.lean) checks the constants. The result is **$X<2^{123}$**.

## 2. Three ways to normalize the inputs

The [global power argument](PowerCases.lean) supplies a nonzero displacement $d$ divisible by 25, a coprime pair $(a,d)$, and a fifth power at each cyclotomic factor. [FifthSplit](FifthSplit.lean) specializes the factor to every primitive fifth root $s$ in any field. Write $c$ for the branch label.

| Branch | $(a,d)$ | Factor equal to a fifth power | Common upper bound $H$ on both magnitudes |
|---|---|---|---|
| Plain, $c=0$ | $(x,y)$ or $(y,x)$ | $a-ds$ | $2^{123}$ |
| Plus, $c=1$ | $(y,x-y)$ | $a+d/(1-s)$ | $2^{124}$ |
| Minus, $c=-1$ | $(y,x+y)$ | $a+d/(-1-s)$ | $2^{124}$ |

The Lean definition uses the equation after multiplying by the denominator. The plain branch with exchanged coordinates uses inversion of the primitive root. The bound for the other two uses $|x\pm y|\le |x|+|y|$.

## 3. Necessary congruences

At an auxiliary prime $q\ne5$, first allow $q\mid d$, the point at infinity. Otherwise take $t=a/d\bmod q$.

* If $5\mid q-1$, let $s$ run through the four primitive fifth roots in the prime field. Put $g(s)=-s$ in the plain branch and $g(s)=1/(c-s)$ otherwise. All **nonzero** values $(t+g(s))^{(q-1)/5}$ must agree because multiplication by the same $d^{(q-1)/5}$ sends each to 1. The test allows zeros.
* Otherwise take degree $b=2$ for $q\equiv4\bmod5$ and $b=4$ for the other nonsplit primes. Write $L=(q^b-1)/5$. Then $q-1$ divides $L$, so $d^L=1$ in the residue field. Put $(U,V)=(t-s,1)$ for the plain branch and $(U,V)=((c-s)t+1,c-s)$ otherwise. Every solution satisfies $U^{L+1}=U V^L$. [FifthQuad](FifthQuad.lean) proves that the four evaluations determine the cubic remainder modulo $\Phi_5(T)$. [FifthNonsplit](FifthNonsplit.lean) proves the necessary test over that algebra.

For nonsplit primes the Python checker uses $U^L=V^L$. These tests agree because $U$ is nonzero at every primitive root. Indeed, $U=0$ would put $s$ in the prime field, contrary to $5\nmid q-1$. The Lean test works directly with the multiplied equation.

## 4. One integer that would be too small

A certificate gives an integral binary form
$$
P(a,d)=\sum_{j=0}^D f_j a^j d^{D-j}.
$$
Every selected prime gets a positive exponent $m$. The search used $m=\lfloor D/(1+N_q)\rfloor$ with $N_q$ the number of admissible finite residues. Lean checks the supplied exponents directly.

* At infinity, $q^{\max(0,m-D+j)}\mid f_j$ is enough for $q^m\mid P(a,d)$. The same rule with base 25 and exponent $D$ applies at the known displacement.
* For every admissible finite $t$, substitute $a=(a-td)+td$. Require the Taylor coefficient of order $k<m$ of $P(T,1)$ at $t$ to be divisible by $q^{m-k}$. Each term now contains $q^m$. [FifthForm](FifthForm.lean) proves this by repeated synthetic division. Python uses a truncated Horner expansion.
* [FifthWitness](FifthWitness.lean) removes the integer content and trailing powers of $d$. It checks that the remaining polynomial has no projective root modulo one small witness prime. Coprimality rules out both coordinates vanishing together. Since $d\ne0$, the original value is nonzero.
* [FifthProof](FifthProof.lean) combines the coprime divisors and the triangle inequality. If a solution existed, the integer $M=25^D\prod_q q^m$ would satisfy
$$
M\le |P(a,d)|\le H^D\sum_j|f_j|<M .
$$
All three strict comparisons use exact integers.

| Input | Degree $D$ | Witness prime | Auxiliary primes | Finite residues tested | Admissible | Proved factor by which $M$ exceeds the upper bound |
|---|---:|---:|---:|---:|---:|---:|
| [Plain](certificates/chart0.json) | 106 | 457 | 506 | 2,427,201 | 23,447 | at least $2^{61}$ |
| [Plus](certificates/chart1.json) | 80 | 353 | 420 | 1,576,851 | 15,208 | at least $2^{108}$ |
| [Minus](certificates/chart2.json) | 80 | 317 | 420 | 1,576,851 | 15,208 | at least $2^{108}$ |

The last column comes from the independent integer check. Lean requires only the strict inequality. Prime counts are per branch and can overlap. The 5,580,903 tests concern residue classes across primes and branches.

## 5. How the polynomials were found

The local divisibility constraints are linear congruences in the $f_j$. I used an integer lattice of coefficient vectors satisfying these congruences and the existing LLL implementation in FLINT to find short vectors. For each degree $j$, the Newton factors cycle through the admissible residues separately at each prime, combined by the Chinese remainder theorem. The leading coefficient supplies the prime powers still needed at degree $j$ and at infinity. The search restricted the ordinary degree of $P(T,1)$ to 100 or 74, leaving six factors of $d$ in each form. The saved vectors are the complete witnesses. Reproducing the search or trusting the lattice software is unnecessary.

## 6. Recheck the computation

From this directory, the following commands use only the Python standard library.

~~~sh
python3 -EB verify_fifth.py
python3 -EB encode_fifth.py --check
~~~

The second command regenerates the three Lean data modules in memory and checks byte equality. The JSON files store signed hexadecimal coefficients in ascending order. The degree includes the trailing zero coefficients. The [axiom report](theorem-checks.txt) lists the dependencies of the proofs for these three inputs. All three are checked by the Lean kernel.

## 7. How the kernel checks all 1,346 rows

One row covers one prime in one branch. It checks the point at infinity, the field data, and every finite residue for that prime. The original data and the final Boolean predicate in [FifthProof](FifthProof.lean) are unchanged.

1. [KernelFast](KernelFast.lean) proves that a bounded trial division suffices for these primes. Every test first checks $2 \le q < 129^2$. A composite has a divisor between 2 and its square root, so the loop checks potential divisors below both $129$ and $q$. The upper endpoint excludes the number itself. This avoids an expensive evaluation of the general primality predicate.
2. [KernelExtension](KernelExtension.lean) computes in the same four-dimensional algebra with natural-number coordinates. It proves that the modular representation respects multiplication and powers. In the expression $n-v$, adding $qv$ before subtracting $v$ avoids truncated subtraction. Every rejection is justified in the original arithmetic.
3. [Generated proofs](generate_kernel.py) invoke `decide +kernel` for one row at a time. The index is part of each theorem's type. The [plain](FifthEvalPlain.lean), [plus](FifthEvalPlus.lean) and [minus](FifthEvalMinus.lean) modules combine adjacent index ranges until they cover all 506, 420 and 420 rows respectively.
4. [KernelBook](KernelBook.lean) checks that the covered range is the whole list. It proves the remaining obligations for the modulus product, coprimality, the witness prime, nonvanishing, the displacement at 5, and the strict size comparison. Its conclusion is the original `Evidence.valid` predicate. Missing a row, changing the sign or using the wrong polynomial would break this implication or the corresponding application.

The three proofs therefore supply the original [CertificateResults](FifthReduction.lean) with no evaluation axioms. The Python generator chooses how to divide the work. Lean checks the resulting proof terms.

## 8. Replay individual rows with the original evaluator

The optional [row replay](kernel_rows.py) checks individual primes with `decide +kernel` after the project has compiled. Each theorem checks the supplied prime number as well as the entire local test. The tests below include a large prime, split and nonsplit reductions, and all three branches.

~~~sh
python3 -EB kernel_rows.py Plain 2 3 11 271
python3 -EB kernel_rows.py Plus 2 11 13001
python3 -EB kernel_rows.py Minus 2 11 311
~~~

These additional spot checks use the original, slower evaluator directly. [Negative controls](negative_controls.py) also test the Python checker against corrupted witnesses.
