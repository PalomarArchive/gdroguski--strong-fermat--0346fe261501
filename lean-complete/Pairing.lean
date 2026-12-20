module

public import Rank

@[expose] public section
open NumberField Module
open scoped NumberField

namespace StrongFermat
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

/-- Algebraic part of §5 after the geometric pairing calculation.
J models rational divisor classes and A the classes over an algebraic closure.
The sign convention t = ζ-1 changes only the sign of the desired preimage. -/
theorem descend_by_pairing {ζ : K} (hr : IsPrimitiveRoot ζ p)
    {J A Γ : Type*} [AddCommGroup J] [Module (𝓞 K) J]
    [AddCommGroup A] [Module (𝓞 K) A]
    (ι : J →ₗ[𝓞 K] A) (inj : Function.Injective ι)
    (act : Γ → A →ₗ[𝓞 K] A)
    (fixed : ∀ a, (∀ σ, act σ a = a) → ∃ j, ι j = a)
    (divide : ∀ j, ∃ q, (p:𝓞 K) • q = ι j)
    (ev : J → Classes p K)
    (trivialPairing : A → Prop)
    (recip : ∀ x y q, ev x = ev y → (p:𝓞 K) • q = ι (x-y) →
      ∀ σ, trivialPairing (act σ q - q))
    (orthogonal : ∀ v, (p:𝓞 K) • v = 0 → trivialPairing v →
      ∃ w, (p:𝓞 K) • w = 0 ∧ (hr.toInteger-1) • w = v)
    (rational : ∀ x σ, act σ (ι x) = ι x)
    (x y : J) (hxy : ev x = ev y) : ∃ j, (hr.toInteger-1) • j = x-y := by
  obtain ⟨q,hq⟩ := divide (x-y)
  obtain ⟨m,hm⟩ := hr.toInteger_sub_one_dvd_prime'
  have hf : ∀ σ, act σ (m • q) = m • q := by
    intro σ
    have ht : (p:𝓞 K) • (act σ q - q) = 0 := by
      rw [smul_sub,← map_smul,hq,rational,sub_self]
    obtain ⟨w, hw, hw'⟩ := orthogonal _ ht (recip x y q hxy hq σ)
    rw [map_smul,← sub_eq_zero,← smul_sub,← hw',← mul_smul,mul_comm,← hm,hw]
  obtain ⟨j,hj⟩ := fixed _ hf
  exact ⟨j,inj (by rw [map_smul,hj,← mul_smul,← hm,hq])⟩

/-- It suffices to check linearity for rotation, because ζ generates
the full ring of integers over the rational integers. -/
theorem rotation_linear {ζ : K} (hr : IsPrimitiveRoot ζ p)
    {J V : Type*} [AddCommGroup J] [Module (𝓞 K) J]
    [AddCommGroup V] [Module (𝓞 K) V]
    (L : J →+ V) (rot : ∀ x, L (hr.toInteger • x) = hr.toInteger • L x)
    (a : 𝓞 K) (x : J) : L (a • x) = a • L x := by
  have ha : a ∈ Algebra.adjoin ℤ ({hr.toInteger} : Set (𝓞 K)) := by
    rw [← hr.integralPowerBasis_gen, hr.integralPowerBasis.adjoin_gen_eq_top]
    exact Algebra.mem_top
  suffices hh : ∀ y, L (a • y) = a • L y from hh x
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact rot
  | algebraMap z =>
    intro y
    simp [Int.cast_smul_eq_zsmul]
  | add z w _ _ hz hw =>
    intro y
    rw [add_smul, map_add, hz, hw, add_smul]
  | mul z w _ _ hz hw =>
    intro y
    rw [mul_smul,hz,hw,mul_smul]

end
end StrongFermat

#print axioms StrongFermat.descend_by_pairing
#print axioms StrongFermat.rotation_linear
