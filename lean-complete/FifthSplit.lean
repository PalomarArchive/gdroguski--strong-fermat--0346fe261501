module

public import FifthWitness

@[expose] public section
open StrongFermat.Sieve.Fifth
open NumberField Polynomial
open scoped NumberField
namespace StrongFermat.Certificate

/-- All four conjugate factors are fifth powers after reduction in every field. -/
def Chart (c a d : ℤ) : Prop :=
  ∀ (F : Type) [Field F] (s : F), IsPrimitiveRoot s 5 → ∃ w : F,
    (if c = 0 then (a:F) - d*s else ((c:F)-s)*a+d) =
      (if c = 0 then 1 else (c:F)-s) * w^5

theorem chart (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
    (c a d : ℤ)
    (hu : ∀ s : 𝓞 K, IsPrimitiveRoot s 5 → ∃ w : 𝓞 K,
      (if c = 0 then (a:𝓞 K)-d*s else ((c:𝓞 K)-s)*a+d) =
      (if c = 0 then 1 else (c:𝓞 K)-s)*w^5) : Chart c a d := by
  intro F inst t ht
  have hp := IsCyclotomicExtension.zeta_spec 5 ℚ K
  have he : aeval t (minpoly ℤ hp.integralPowerBasis.gen) = 0 := by
    rw [hp.integralPowerBasis_gen, ← minpoly.algebraMap_eq RingOfIntegers.coe_injective,
      show algebraMap (𝓞 K) K hp.toInteger = IsCyclotomicExtension.zeta 5 ℚ K from rfl, ← cyclotomic_eq_minpoly hp (by decide),
      aeval_def, ← eval_map, map_cyclotomic]
    exact ht.isRoot_cyclotomic (by decide)
  let f := hp.integralPowerBasis.lift t he
  have hf : f hp.toInteger = t := by rw [← hp.integralPowerBasis_gen,PowerBasis.lift_gen]
  obtain ⟨w, hw⟩ := hu hp.toInteger hp.toInteger_isPrimitiveRoot
  refine ⟨f w,?_⟩
  simpa only [apply_ite f,map_sub,map_mul,map_add,map_intCast,hf,map_one,map_pow]
    using congrArg f hw

/-- The four offsets in the prime field are supplied explicitly. -/
structure SplitRow where
  r : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  z : ℕ

def attests (q : ℕ) (c : ℤ) (r b : ℕ) : Bool :=
  if c = 0 then (r+b)%q == 0 else
    ((c-r)*b-1) % (q:ℤ) == 0

def SplitRow.ok (R : SplitRow) (q : ℕ) (c : ℤ) : Bool :=
  R.r^5 % q == 1 && R.r % q != 1 && (q-1)%5 == 0 &&
    attests q c R.r R.u && attests q c (R.r^2) R.v &&
    attests q c (R.r^3) R.w && attests q c (R.r^4) R.z

def SplitRow.rejects (R : SplitRow) (q t : ℕ) : Bool := cross q R.u R.v R.w R.z t

variable {q : ℕ} [Fact q.Prime] {a c d : ℤ} {t : ℕ}

lemma char_one (ch : Chart c a d) (hd : ¬ (q:ℤ) ∣ d)
    (ht : (q:ℤ) ∣ a-t*d) (hq : 5 ∣ q-1) (r b : ℕ)
    (hr : IsPrimitiveRoot (r:ZMod q) 5) (ha : attests q c r b = true) :
    let V := (t+b)^((q-1)/5)%q
    V = 0 ∨ (V:ZMod q) * (d:ZMod q)^((q-1)/5) = 1 := by
  have hd' : (d:ZMod q) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv : (a:ZMod q) = t*d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at ht
    exact sub_eq_zero.mp ht
  obtain ⟨w,hw⟩ := ch (ZMod q) r hr
  have h : ((t:ZMod q)+b)*d=w^5 := by
    by_cases hc : c = 0
    · simp [hc] at hw
      simp only [attests,hc,ite_true,beq_iff_eq] at ha
      have hh : (r:ZMod q)+b=0 := by
        rw [←Nat.cast_add,ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero ha
      linear_combination hw + (d:ZMod q)*hh - hv
    · simp only [attests,hc,ite_false,beq_iff_eq] at ha
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero ha)
      push_cast at hh
      simp only [hc,ite_false] at hw
      linear_combination (b:ZMod q)*hw + (w^5-a)*hh - hv
  let V := (t+b)^((q-1)/5)%q
  have vv : (V:ZMod q) = ((t:ZMod q)+b)^((q-1)/5) := by
    simp [V]
  by_cases hw0 : w = 0
  · left
    rw [hw0,zero_pow (by decide : 5 ≠ 0)] at h
    have H := (mul_eq_zero.mp h).resolve_right hd'
    have hpos : 0 < (q-1)/5 := Nat.div_pos (Nat.le_of_dvd
      (by have := (Fact.out : q.Prime).one_lt; omega) hq) (by decide)
    rw [H,zero_pow hpos.ne'] at vv
    have hh := congrArg ZMod.val vv
    rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (show V < q from Nat.mod_lt _ (Fact.out : q.Prime).pos)] at hh
    exact hh
  · right
    rw [vv,←mul_pow,h,←pow_mul,Nat.mul_div_cancel' hq,ZMod.pow_card_sub_one_eq_one hw0]

lemma split_sound (ch : Chart c a d) (hd : ¬ (q:ℤ) ∣ d) (ht : (q:ℤ) ∣ a-t*d)
    (R : SplitRow) (hok : R.ok q c = true) : R.rejects q t ≠ true := by
  simp only [SplitRow.ok,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨⟨hpow,hn⟩,hq⟩,hu⟩,hv⟩,hw⟩,hz⟩ := hok
  have hr : IsPrimitiveRoot (R.r:ZMod q) 5 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime
    · apply ZMod.val_injective
      rw [←Nat.cast_pow,ZMod.val_natCast,ZMod.val_one,hpow]
    · intro he
      apply hn
      simpa only [ZMod.val_natCast,ZMod.val_one] using congrArg ZMod.val he
  have H := char_one ch hd ht (Nat.dvd_of_mod_eq_zero hq)
  have U := H _ _ hr hu
  have V := H _ _ (by rw [Nat.cast_pow]; exact hr.pow_of_coprime 2 (by decide)) hv
  have W := H _ _ (by rw [Nat.cast_pow]; exact hr.pow_of_coprime 3 (by decide)) hw
  have Z := H _ _ (by rw [Nat.cast_pow]; exact hr.pow_of_coprime 4 (by decide)) hz
  have no (x y : ℕ)
      (hx : x=0 ∨ (x:ZMod q)*(d:ZMod q)^((q-1)/5)=1)
      (hy : y=0 ∨ (y:ZMod q)*(d:ZMod q)^((q-1)/5)=1)
      (bx : x < q) (by' : y < q) : diff x y ≠ true := by
    simp only [Ne,diff,Bool.and_eq_true,bne_iff_ne]
    rintro ⟨⟨h1,h2⟩,h3⟩
    have h0 : (d:ZMod q) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have eq := mul_right_cancel₀ (pow_ne_zero _ h0)
      ((hx.resolve_left h1).trans (hy.resolve_left h2).symm)
    exact h3 (by simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt bx,Nat.mod_eq_of_lt by']
      using congrArg ZMod.val eq)
  have m (x : ℕ) : x%q < q := Nat.mod_lt _ (Fact.out : q.Prime).pos
  simp only [Ne,SplitRow.rejects,cross,Bool.or_eq_true]
  rintro (((((u|u)|u)|u)|u)|u)
  · exact no _ _ U V (m _) (m _) u
  · exact no _ _ U W (m _) (m _) u
  · exact no _ _ U Z (m _) (m _) u
  · exact no _ _ V W (m _) (m _) u
  · exact no _ _ V Z (m _) (m _) u
  · exact no _ _ W Z (m _) (m _) u

end StrongFermat.Certificate
