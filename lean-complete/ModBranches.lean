module

public import ModSieve

@[expose] public section
namespace StrongFermat.Sieve
open NumberField
open scoped NumberField
noncomputable section

def Tests (p q : ℕ) [Fact q.Prime] (r : ZMod q) : Prop :=
  r ^ p = 1 ∧ r ≠ 1 ∧ p ∣ q-1 ∧
  forbid p q (fun a => -a) r ∧
  forbid p q (fun a => (1-a)⁻¹) r ∧
  forbid p q (fun a => (-1-a)⁻¹) r


variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- At the zero chart Y is the displacement. -/
theorem zero_dvd (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {r : ZMod q} (tst : Tests p q r) (x y : ℤ)
    (hu : ∀ s : 𝓞 K, IsPrimitiveRoot s p → ∃ w : 𝓞 K, (x:𝓞 K)-y*s=w^p) : (q:ℤ) ∣ y := by
  obtain ⟨hr,hn,hd,hf,-⟩ := tst
  have hp := IsCyclotomicExtension.zeta_spec p ℚ K
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hnz
  apply excluded (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hr hn)) hd hf
    (t := (x : ZMod q)/y) hnz
  intro s hs
  obtain ⟨f,hf⟩ := specialize hp hs
  obtain ⟨w, hw⟩ := hu hp.toInteger hp.toInteger_isPrimitiveRoot
  have H := congrArg f hw
  rw [map_sub,map_mul,map_intCast,map_intCast,hf,map_pow] at H
  exact ⟨f w,by rw [add_mul,div_mul_cancel₀ _ hnz,neg_mul,mul_comm s,← sub_eq_add_neg,H]⟩

/-- At the other two charts the displacement is X-cY for c=±1. -/
theorem shifted_dvd (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp5 : 5 ≤ p) {r : ZMod q} (tst : Tests p q r) (x y c : ℤ)
    (hc : c = 1 ∨ c = -1)
    (hu : ∀ s : 𝓞 K, IsPrimitiveRoot s p →
      ∃ w : 𝓞 K, (x:𝓞 K)-y*s=(c-s)*w^p) : (q:ℤ) ∣ x-c*y := by
  obtain ⟨hr,hn,hd,-,hpos,hneg⟩ := tst
  have hp := IsCyclotomicExtension.zeta_spec p ℚ K
  have hpr : p.Prime := Fact.out
  have hc' : forbid p q (fun a => ((c:ZMod q)-a)⁻¹) r := by
    rcases hc with rfl|rfl
    · simpa using hpos
    · simpa using hneg
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul]
  by_contra hnz
  apply excluded (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hr hn)) hd hc'
    (t := (y:ZMod q)/(x-c*y)) hnz
  intro s hs
  obtain ⟨f,hf⟩ := specialize hp hs
  obtain ⟨w, hw⟩ := hu hp.toInteger hp.toInteger_isPrimitiveRoot
  have H := congrArg f hw
  simp only [map_sub,map_mul,map_intCast,hf,map_pow] at H
  have hden : (c:ZMod q)-s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have H2 : s^2=1 := by rw [← heq]; rcases hc with rfl|rfl <;> norm_num
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((hs.pow_eq_one_iff_dvd 2).mp H2)
  refine ⟨f w,?_⟩
  rw [add_mul,div_mul_cancel₀ _ hnz]
  field_simp
  linear_combination H

theorem swap (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (x y : ℤ)
    (hu : ∀ s : 𝓞 K, IsPrimitiveRoot s p → ∃ w : 𝓞 K, (x:𝓞 K)-y*s=(-s)*w^p)
    (s : 𝓞 K) (hs : IsPrimitiveRoot s p) :
    ∃ w : 𝓞 K, (y:𝓞 K)-x*s=w^p := by
  have prime : p.Prime := Fact.out
  have hc : Nat.Coprime (p-1) p := (Nat.coprime_self_sub_left prime.pos).mpr (Nat.coprime_one_left p)
  obtain ⟨w, hw⟩ := hu _ (hs.pow_of_coprime _ hc)
  have he : s^(p-1)*s=1 := by rw [pow_sub_one_mul prime.ne_zero,hs.pow_eq_one]
  refine ⟨w,?_⟩
  linear_combination -s * hw + (w^p-y)*he

end
end StrongFermat.Sieve
