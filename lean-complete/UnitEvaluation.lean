module

public import Evaluation
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section
open NumberField IsDedekindDomain FractionalIdeal
open scoped NumberField nonZeroDivisors
namespace StrongFermat
noncomputable section


/-- If every fractional ideal exponent is divisible by p then the fractional
ideal is a p-th power. The root is constructed by dividing the exponents. -/
theorem ideal_root {K : Type*} [Field K] [NumberField K]
    (p : ℕ) {I : FractionalIdeal (𝓞 K)⁰ K} (hn : I ≠ 0)
    (div : ∀ v, (p:ℤ) ∣ count K v I) :
    ∃ B : FractionalIdeal (𝓞 K)⁰ K, B^p = I := by
  classical
  let f (v : HeightOneSpectrum (𝓞 K)) :=
    (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (count K v I / (p:ℤ))
  have hs : Function.HasFiniteMulSupport f := by
    refine (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)).subset ?_
    intro v hv
    change ¬ count K v I = 0
    intro he
    exact hv (by simp [f,he])
  refine ⟨∏ᶠ v, f v, ?_⟩
  rw [finprod_pow hs]
  apply Eq.trans _ (FractionalIdeal.finprod_heightOneSpectrum_factorization' K hn)
  apply finprod_congr
  intro v
  unfold f
  rw [← zpow_natCast,← zpow_mul,Int.ediv_mul_cancel (div v)]

/-- End of the global valuation step. Only the base field has to be principal. -/
theorem unit_from_counts {p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {a : K} (ha : a ≠ 0)
    (div : ∀ v, (p:ℤ) ∣ count K v (spanSingleton (𝓞 K)⁰ a)) :
    ∃ (e : (𝓞 K)ˣ) (z : K), ((e : 𝓞 K):K)*z^p = a := by
  let : IsPrincipalIdealRing (𝓞 K) := small_pid p K hp
  obtain ⟨B,hB⟩ := ideal_root p (by rw [Ne,spanSingleton_eq_zero_iff]; exact ha) div
  obtain ⟨z,hz⟩ := (FractionalIdeal.isPrincipal_iff B).mp inferInstance
  rw [hz, ← map_pow] at hB
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp hB
  exact ⟨u,z,hu⟩

/-- Choose global unit classes for evaluations on rational divisor classes.
Equality of the chosen unit classes forces a p-th power ratio in K. -/
theorem evaluation_classes {p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {J : Type*} (value : J → K) (hn : ∀ x, value x ≠ 0)
    (div : ∀ x v, (p:ℤ) ∣ count K v (spanSingleton (𝓞 K)⁰ (value x))) :
    ∃ ev : J → Classes p K, ∀ x y, ev x = ev y → ∃ z : K, value y = value x*z^p := by
  choose e w hw using fun x => unit_from_counts hp (hn x) (div x)
  let N := (powMonoidHom (α := (𝓞 K)ˣ) p).range
  refine ⟨fun x => QuotientGroup.mk' N (e x), ?_⟩
  intro x y he
  change (QuotientGroup.mk' N) (e x) = (QuotientGroup.mk' N) (e y) at he
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, MonoidHom.mem_range] at he
  obtain ⟨v,hv⟩ := he
  rw [powMonoidHom_apply] at hv
  have heq : e y = e x*v^p := by rw [hv,mul_inv_cancel_left]
  have hwx : w x ≠ 0 := by
    intro hx
    apply hn x
    rw [← hw x,hx,zero_pow (Fact.out : p.Prime).ne_zero,mul_zero]
  refine ⟨((v:𝓞 K):K)*w y/w x,?_⟩
  rw [← hw y,← hw x,heq,Units.val_mul,Units.val_pow_eq_pow_val]
  simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,div_pow,mul_pow]
  field_simp

end
end StrongFermat
#print axioms StrongFermat.unit_from_counts
#print axioms StrongFermat.evaluation_classes
