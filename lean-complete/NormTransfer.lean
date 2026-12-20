module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Polynomial Algebra Finset Module IsCyclotomicExtension NumberField
open scoped NumberField

namespace StrongFermat
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

/-- The characteristic polynomial of a primitive p-th root, evaluated at a rational point. -/
theorem norm_linear (ζ : K) (hζ : IsPrimitiveRoot ζ p) (x : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K x - ζ) = ∑ i ∈ range p, x^i := by
  let E := AlgebraicClosure K
  have hp : p.Prime := Fact.out
  have hirr := cyclotomic.irreducible_rat hp.pos
  have hz : IsPrimitiveRoot (algebraMap K E ζ) p :=
    hζ.map_of_injective (algebraMap K E).injective
  apply (algebraMap ℚ E).injective
  rw [norm_eq_prod_embeddings]
  have hev : (∏ σ : K →ₐ[ℚ] E, σ (algebraMap ℚ K x - ζ)) =
      eval (algebraMap ℚ E x) (cyclotomic p E) := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod, ← @Finset.prod_attach E E,
        ← univ_eq_attach]
    refine Fintype.prod_equiv (hζ.embeddingsEquivPrimitiveRoots E hirr) _ _ fun σ => ?_
    simp
  rw [hev, cyclotomic_prime, eval_finsetSum]
  simp

/-- Homogenization, including the axis where the scaling denominator is zero. -/
theorem norm_binary (ζ : K) (hζ : IsPrimitiveRoot ζ p) (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a - algebraMap ℚ K b * ζ) =
      ∑ i ∈ range p, a^i * b^(p-1-i) := by
  have hp : p.Prime := Fact.out
  have hdim := (IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hp.pos)).trans
    (Nat.totient_prime hp)
  by_cases hb : b = 0
  · subst b
    rw [map_zero, zero_mul, sub_zero, Algebra.norm_algebraMap, hdim]
    rw [Finset.sum_eq_single_of_mem (p-1) (mem_range.mpr (by have := hp.pos; omega))]
    · simp
    · intro i hi hne
      have := mem_range.mp hi
      rw [zero_pow (show p-1-i ≠ 0 by omega), mul_zero]
  have he : algebraMap ℚ K a - algebraMap ℚ K b * ζ =
      algebraMap ℚ K b * (algebraMap ℚ K (a/b) - ζ) := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hb]
  rw [he, map_mul, Algebra.norm_algebraMap, hdim, norm_linear ζ hζ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hex : p - 1 = i + (p-1-i) := by omega
  rw [div_pow, show b^(p-1) = b^i * b^(p-1-i) by rw [← pow_add, ← hex]]
  field_simp

theorem norm_int_form (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p) (u v : ℤ) :
    Algebra.norm ℤ ((u : 𝓞 K) + (v : 𝓞 K) * ζ) =
      ∑ i ∈ range p, u^i * (-v)^(p-1-i) := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  simpa using norm_binary (ζ : K) hζ u (-v)

theorem ramified_norm (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p) (h2 : p ≠ 2) :
    Ideal.absNorm (Ideal.span {1 - ζ}) = p := by
  have hp : p.Prime := Fact.out
  have hn : Algebra.norm ℤ (ζ - 1) = (p : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    simpa using hζ.norm_sub_one_of_prime_ne_two' (cyclotomic.irreducible_rat hp.pos) h2
  rw [← neg_sub ζ, Ideal.span_singleton_neg, Ideal.absNorm_span_singleton, hn]
  simp


/-- From the ideal in the Gras–Quême question to the exact polynomial input.
No principality of the auxiliary ideal is assumed. The sign of z is allowed
by the signed polynomial theorem, so absolute norms suffice. -/
theorem ideal_to_polynomial (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p) (h2 : p ≠ 2)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K))
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    ∃ z : ℤ, (∑ i ∈ range p, u^i * (-v)^(p-1-i)) = (p : ℤ)^e * z^p := by
  have H := congrArg Ideal.absNorm h
  rw [map_mul, map_pow, map_pow, ramified_norm ζ hζ h2, Ideal.absNorm_span_singleton,
    norm_int_form ζ hζ] at H
  have habs : (∑ i ∈ range p, u^i * (-v)^(p-1-i)).natAbs =
      ((p : ℤ)^e * (Ideal.absNorm I : ℤ)^p).natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using H
  rcases Int.natAbs_eq_natAbs_iff.mp habs with hpos | hneg
  · exact ⟨_, hpos⟩
  · refine ⟨-(Ideal.absNorm I : ℤ), ?_⟩
    rw [(Fact.out : p.Prime).odd_of_ne_two h2 |>.neg_pow, mul_neg]
    exact hneg

end StrongFermat

#print axioms StrongFermat.norm_binary
#print axioms StrongFermat.norm_int_form
#print axioms StrongFermat.ramified_norm
#print axioms StrongFermat.ideal_to_polynomial
