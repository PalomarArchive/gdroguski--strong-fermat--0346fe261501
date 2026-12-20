module

public import NormTransfer
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open NumberField NumberField.InfinitePlace IsCyclotomicExtension Polynomial
open scoped NumberField nonZeroDivisors Real

namespace StrongFermat

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

/-- Every proper ideal of norm less than p would identify two distinct p-th
roots of unity. This uses all ideals, without a splitting-type computation. -/
theorem small_norm_top (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p) (h2 : p ≠ 2)
    (I : (Ideal (𝓞 K))⁰) (hlt : Ideal.absNorm I.val < p) : I.val = ⊤ := by
  let J := I.val
  let q := Ideal.Quotient.mk J
  have hp : p.Prime := Fact.out
  have hpw : ζ ^ p = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow, map_one]
    exact hζ.pow_eq_one
  have hcard : Nat.card (𝓞 K ⧸ J) = Ideal.absNorm J :=
    (Submodule.cardQuot_apply J).symm
  have hpos : 0 < Ideal.absNorm J := Ideal.absNorm_pos_of_nonZeroDivisors I
  have : Finite (𝓞 K ⧸ J) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpos.ne')
  have hq : q ζ = 1 := by
    by_contra hn
    have hr : IsPrimitiveRoot (q ζ) p := by
      rw [IsPrimitiveRoot.iff_orderOf]
      exact orderOf_eq_prime (by rw [← map_pow, hpw, map_one]) hn
    have inj : Function.Injective (fun i : Fin p => (q ζ)^i.val) :=
      fun i j he => Fin.ext (hr.pow_inj i.isLt j.isLt he)
    have hc := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_fin, hcard] at hc
    exact hlt.not_ge hc
  have hmem : 1 - ζ ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (1-ζ) = 0
    rw [map_sub, map_one, hq, sub_self]
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr hmem)
  rw [ramified_norm ζ hζ h2] at hd
  exact Ideal.absNorm_eq_one_iff.mp ((Nat.dvd_prime hp).mp hd |>.resolve_right hlt.ne)

private theorem minkowski_lt (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp : p = 5 ∨ p = 7) :
    (4 / π) ^ nrComplexPlaces K *
       ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        √|((NumberField.discr K) : ℝ)|) < (p : ℝ) := by
  have prime : p.Prime := Fact.out
  have dim := (IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat prime.pos)).trans
    (Nat.totient_prime prime)
  have hc := card_add_two_mul_card_eq_rank K
  rw [dim] at hc
  have hπ : 4 / π ≤ (4/3 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hu : (4 / π) ^ nrComplexPlaces K ≤ (4/3 : ℝ) ^ ((p-1)/2) :=
    (pow_le_pow_left₀ (by positivity) hπ _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [dim, IsCyclotomicExtension.Rat.discr_prime p K]
  rcases hp with rfl | rfl
  · norm_num [Nat.factorial]
    have h : Real.sqrt 125 ≤ 12 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  · norm_num [Nat.factorial]
    have h : Real.sqrt 16807 ≤ 130 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith

/-- Class number one for both fields required in §4. -/
theorem small_pid (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp : p = 5 ∨ p = 7) : IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  have hlt : Ideal.absNorm I.val < p := by
    exact_mod_cast hI.trans_lt (minkowski_lt p K hp)
  have hζ := zeta_spec p ℚ K
  have htop := small_norm_top hζ.toInteger (p := p) (K := K) (by exact hζ) (by omega) I hlt
  rw [htop]
  exact ⟨1, by simp⟩

end StrongFermat
#print axioms StrongFermat.small_pid
