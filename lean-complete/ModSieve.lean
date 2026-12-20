module

public import PowerCases

@[expose] public section

open NumberField Polynomial
open scoped NumberField
namespace StrongFermat.Sieve
noncomputable section

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Every primitive pth root in F_q is the image of the chosen integral
primitive root. The input supplies a global root before reduction. -/
theorem specialize {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {r : K} (hr : IsPrimitiveRoot r p)
    {t : ZMod q} (ht : IsPrimitiveRoot t p) :
    ∃ f : 𝓞 K →+* ZMod q, f hr.toInteger = t := by
  have hp : p.Prime := Fact.out
  have he : aeval t (minpoly ℤ hr.integralPowerBasis.gen) = 0 := by
    rw [hr.integralPowerBasis_gen, ← minpoly.algebraMap_eq RingOfIntegers.coe_injective,
      show algebraMap (𝓞 K) K hr.toInteger = r from rfl, ← cyclotomic_eq_minpoly hr hp.pos,
      aeval_def, ← eval_map, map_cyclotomic]
    exact ht.isRoot_cyclotomic hp.pos
  exact ⟨(hr.integralPowerBasis.lift t he).toRingHom, by
    change hr.integralPowerBasis.lift t he hr.toInteger = t
    rw [← hr.integralPowerBasis_gen, PowerBasis.lift_gen]⟩

def clash (p q : ℕ) [Fact q.Prime] (t a b : ZMod q) : Bool :=
  let i := (q-1)/p
  let x := (t+a)^i
  let y := (t+b)^i
  x != 0 && y != 0 && x != y

def forbid (p q : ℕ) [Fact q.Prime] (g : ZMod q → ZMod q) (r : ZMod q) : Prop :=
  ∀ t : Fin q, ∃ i j : Fin p, 0 < i.val ∧ 0 < j.val ∧
    clash p q (t.val:ZMod q) (g (r^i.val)) (g (r^j.val)) = true

theorem excluded {g : ZMod q → ZMod q} {r : ZMod q} (hr : IsPrimitiveRoot r p)
    (hd : p ∣ q-1) (hf : forbid p q g r)
    {t d : ZMod q} (hn : d ≠ 0)
    (vall : ∀ s : ZMod q, IsPrimitiveRoot s p → ∃ w, (t+g s)*d = w^p) : False := by
  have hp : p.Prime := Fact.out
  have H (i : Fin p) (hi : 0 < i.val) (hne : (t+g (r^i.val))^((q-1)/p) ≠ 0) :
      (t+g (r^i.val))^((q-1)/p)*d^((q-1)/p)=1 := by
    have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi i.isLt)).symm
    obtain ⟨w, hw⟩ := vall _ (hr.pow_of_coprime _ hc)
    have hpos : 0 < (q-1)/p := Nat.div_pos (Nat.le_of_dvd
      (by have := (Fact.out : q.Prime).one_lt; omega) hd) hp.pos
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero] at hw
      exact hne (by rw [(mul_eq_zero.mp hw).resolve_right hn,zero_pow hpos.ne'])
    rw [← mul_pow, hw, ← pow_mul, Nat.mul_div_cancel' hd, ZMod.pow_card_sub_one_eq_one hw0]
  obtain ⟨i,j,hi,hj,he⟩ := hf ⟨t.val,t.val_lt⟩
  simp only [clash, ZMod.natCast_zmod_val, Bool.and_eq_true, bne_iff_ne] at he
  exact he.2 (mul_right_cancel₀ (pow_ne_zero _ hn) ((H i hi he.1.1).trans (H j hj he.1.2).symm))

end
end StrongFermat.Sieve
