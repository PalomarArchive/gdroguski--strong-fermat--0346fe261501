module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Strong Fermat for the homogeneous norm polynomial

These statements accompany Grzegorz Roguski's paper
*The Strong Fermat equation via cyclic heights and two Jacobians*.
The polynomial is the norm of u + v ζ for a primitive p-th root ζ.
The polynomial formulation also makes sense on the axes and when u = -v.

The classification for primes at least eleven is a **conditional reduction**.
The hypothesis height is an explicit real inequality for positive, primitive
additive triples. It charges an auxiliary integer M for the distinct primes
appearing to orders one through five in V. All logarithms are natural.
The classification for every prime above three also assumes the separate
exclusions at five and seven. The paper gives the geometric arguments for
those inputs. The comparison here stops before those arguments and the
identification of the polynomial with the ideal norm.

The fourth statement is unconditional. The proof checks a complete table
of congruences, which closes the residual range in the formal reduction.
All statements below use only Lean and Mathlib vocabulary.
-/

public section
set_option autoImplicit false

/-- Theorem 1.1 at primes p ≥ 11, with the numerical height hypothesis of §8.
All primitive signed pairs are included and the natural exponent e has no upper bound. -/
theorem FermatNorm.classify_ge_eleven_of_height
    (height : ∀ T U V M : ℕ, 0 < T → 0 < U → 0 < V →
      T.Coprime U → U.Coprime V → T.Coprime V →
      (T = U + V ∨ U = T + V ∨ V = T + U) →
      (∀ q : ℕ, q.Prime → q ∣ T → 11 ≤ T.factorization q) →
      (∀ q : ℕ, q.Prime → q ∣ U → 6 ≤ U.factorization q) →
      0 < M → (∀ q : ℕ, q.Prime → q ∣ V → V.factorization q < 6 → q ∣ M) →
      9 ≤ (1/3 : ℝ) * Real.log T → max U V ≤ 2*T →
      (0.464 : ℝ) * Real.log T - (5/6 : ℝ) * Real.log M ≤
        Real.log 2 + (1/3 : ℝ) * (Real.log 2 + Real.log T) + 2.861)
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) := by
  sorry

/-- Full polynomial classification from the height estimate and the two
small-prime exclusions. The extra hypotheses concern ordered nontrivial pairs
after changing from the plus convention to the difference of two powers. -/
theorem FermatNorm.classify_of_height_and_small_cases
    (height : ∀ T U V M : ℕ, 0 < T → 0 < U → 0 < V →
      T.Coprime U → U.Coprime V → T.Coprime V →
      (T = U + V ∨ U = T + V ∨ V = T + U) →
      (∀ q : ℕ, q.Prime → q ∣ T → 11 ≤ T.factorization q) →
      (∀ q : ℕ, q.Prime → q ∣ U → 6 ≤ U.factorization q) →
      0 < M → (∀ q : ℕ, q.Prime → q ∣ V → V.factorization q < 6 → q ∣ M) →
      9 ≤ (1/3 : ℝ) * Real.log T → max U V ≤ 2*T →
      (0.464 : ℝ) * Real.log T - (5/6 : ℝ) * Real.log M ≤
        Real.log 2 + (1/3 : ℝ) * (Real.log 2 + Real.log T) + 2.861)
    (small : ∀ (k : ℕ), k = 5 ∨ k = 7 →
      ∀ (x y z : ℤ) (e : ℕ), e ≤ 1 → y ≠ 0 → y.natAbs < x.natAbs →
        x.natAbs.Coprime y.natAbs → x^k - y^k = (x-y)*(k:ℤ)^e*z^k → False)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) := by
  sorry

/-- Section 8 version of Corollary 3.1, conditional on the same height estimate.
The product uses each prime of multiplicity 1 to 5 once. The exponent is 98n/625
for every integer n ≥ 11. The logarithmic loss 3.4332 is larger than 1.14 in §3. -/
theorem FermatNorm.power_difference_of_height
    (height : ∀ T U V M : ℕ, 0 < T → 0 < U → 0 < V →
      T.Coprime U → U.Coprime V → T.Coprime V →
      (T = U + V ∨ U = T + V ∨ V = T + U) →
      (∀ q : ℕ, q.Prime → q ∣ T → 11 ≤ T.factorization q) →
      (∀ q : ℕ, q.Prime → q ∣ U → 6 ≤ U.factorization q) →
      0 < M → (∀ q : ℕ, q.Prime → q ∣ V → V.factorization q < 6 → q ∣ M) →
      9 ≤ (1/3 : ℝ) * Real.log T → max U V ≤ 2*T →
      (0.464 : ℝ) * Real.log T - (5/6 : ℝ) * Real.log M ≤
        Real.log 2 + (1/3 : ℝ) * (Real.log 2 + Real.log T) + 2.861)
    {x y : ℤ} {n : ℕ} (hn : 11 ≤ n) (hy : y ≠ 0)
    (lt : y.natAbs < x.natAbs) (cop : x.natAbs.Coprime y.natAbs) :
    let D := (x^n - y^n).natAbs
    (98/625 : ℝ) * n * Real.log x.natAbs ≤
      Real.log ((∏ q ∈ D.primeFactors.filter (fun q => D.factorization q < 6), q) : ℕ) +
      (8/5 : ℝ) * Real.log 2 + 3.4332 := by
  sorry

/-- Unconditional residual calculation in §8 for p = 11 or 13.
Both bases may have either sign and the larger absolute value must be below 4096. -/
theorem FermatNorm.exclude_bounded_eleven_thirteen
    {p : ℕ} (hp : p = 11 ∨ p = 13) {x y z : ℤ} {e : ℕ}
    (he : e ≤ 1) (cop : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (lt : y.natAbs < x.natAbs)
    (bound : x.natAbs < 4096) :
    x^p - y^p ≠ (x-y)*(p:ℤ)^e*z^p := by
  sorry

end
