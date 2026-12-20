module

public import FifthQuad
public import FifthSplit
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
namespace StrongFermat.Certificate

def numerator (c : ℤ) (t : ℕ) : Quad :=
  if c = 0 then ⟨t,-1,0,0⟩ else ⟨c*t+1,-(t:ℤ),0,0⟩

def denominator (c : ℤ) : Quad :=
  if c = 0 then Quad.one else ⟨c,-1,0,0⟩

/-- Tests in the full four-dimensional algebra. -/
def passes (c : ℤ) (q e k t : ℕ) : Bool :=
  let u := numerator c t
  let v := denominator c
  Quad.same q (Quad.power q u (e+1) k) (Quad.times q u (Quad.power q v e k))

variable {q : ℕ} [Fact q.Prime] {a c d : ℤ} {t e k b : ℕ}

lemma ratio_char {F : Type} [Field F] [Fintype F] [CharP F q]
    (ch : Chart c a d) (hd : ¬ (q:ℤ) ∣ d) (ht : (q:ℤ) ∣ a-t*d)
    (hc : 5*e = Fintype.card F - 1) (hm : q-1 ∣ e)
    (s : F) (hs : IsPrimitiveRoot s 5) :
    (numerator c t).ev s ^(e+1) = (numerator c t).ev s * (denominator c).ev s ^ e := by
  have hd' : (d:ZMod q) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv : (a:F) = t*d := by
    rw [← CharP.intCast_eq_zero_iff F q, Int.cast_sub,Int.cast_mul,Int.cast_natCast] at ht
    exact sub_eq_zero.mp ht
  have hv' : (d:F)^e = 1 := by
    obtain ⟨l,hl⟩ := hm
    have HZ : (q:ℤ) ∣ d^(q-1)-1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_one,
        ZMod.pow_card_sub_one_eq_one hd',sub_self]
    rw [← CharP.intCast_eq_zero_iff F q, Int.cast_sub,Int.cast_pow,Int.cast_one,
        sub_eq_zero] at HZ
    rw [hl,pow_mul,HZ,one_pow]
  obtain ⟨w,hw⟩ := ch F s hs
  have ratio : (numerator c t).ev s * d = (denominator c).ev s * w^5 := by
    rw [hv] at hw
    by_cases h : c=0
    · simp [h,numerator,denominator,Quad.ev,Quad.one] at hw ⊢
      linear_combination hw
    · simp [h,numerator,denominator,Quad.ev] at hw ⊢
      linear_combination hw
  by_cases hw0 : w = 0
  · have dn : (d:F) ≠ 0 := by rwa [Ne,CharP.intCast_eq_zero_iff F q]
    rw [hw0,zero_pow (by decide : 5 ≠ 0),mul_zero] at ratio
    rw [(mul_eq_zero.mp ratio).resolve_right dn,zero_pow (by omega : e+1 ≠ 0),zero_mul]
  · have h := congrArg (·^e) ratio
    rw [mul_pow,mul_pow,←pow_mul,hc,FiniteField.pow_card_sub_one_eq_one w hw0,
      hv',mul_one,mul_one] at h
    rw [pow_succ',h]

theorem nonsplit_sound (ch : Chart c a d) (hd : ¬ (q:ℤ) ∣ d) (ht : (q:ℤ) ∣ a-t*d)
    (hb : b ≠ 0) (he : 5*e = q^b-1) (hm : q-1 ∣ e) (hk : e+1 < 2^k) :
    passes c q e k t = true := by
  classical
  let F := GaloisField q b
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q^b := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card q b hb
  have hdiv : 5 ∣ Nat.card Fˣ := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,hcard,←he]
    exact dvd_mul_right _ _
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 5 hdiv
  have hr : IsPrimitiveRoot (u:F) 5 :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)
  apply Quad.same_ok q hr
  intro s hs
  rw [Quad.power_ok q hs _ _ _ hk,Quad.times_ok q hs,Quad.power_ok q hs _ e _ (by omega)]
  exact ratio_char ch hd ht (by rw [hcard,he]) hm s hs
end StrongFermat.Certificate
