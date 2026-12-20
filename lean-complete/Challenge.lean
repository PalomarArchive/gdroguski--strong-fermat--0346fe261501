module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# The Strong Fermat conjecture for every prime greater than three

These statements correspond to Theorem 1.1 and the ideal implication in
Section 1 of Grzegorz Roguski's paper, and to Gras and Quême, Conjecture 2.4.
Only Mathlib is imported here. The proofs are in AllPrimes.lean.

The two natural-number conditions on p mean that p is a prime greater than
three. For integers, Coprime on the absolute values is ordinary coprimality.
The summation has p terms and evaluates the homogeneous cyclotomic polynomial
even when the two arguments coincide. The variables may have either sign,
one may vanish, and the natural exponent e has no upper bound in the input.
-/

public section
set_option autoImplicit false
open scoped NumberField

namespace StrongFermat

/-- Only eight signed pairs occur, and z is always one. In order, the
three alternatives are the axes, the equal units and the opposite units. -/
theorem polynomial
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) := by
  sorry

/-- In a p-th cyclotomic number field, the given equality of integral
ideals forces the same list. No principality of the auxiliary ideal is
assumed. The exponent e is 1 exactly for opposite units. -/
theorem ideal {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K)) (cop : u.natAbs.Coprime v.natAbs)
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    (e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
    (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
    (e = 1 ∧ u = -v ∧ u.natAbs = 1) := by
  sorry

end StrongFermat
