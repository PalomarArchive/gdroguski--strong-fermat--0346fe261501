module

public import FiveFactors
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.SelectiveFiber Real Polynomial
namespace StrongFermat.Five
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma norm_prim {r : ℂ} (hr : IsPrimitiveRoot r 5) : ‖r‖ = 1 := by
  have H := congrArg Norm.norm hr.pow_eq_one
  rw [norm_pow, norm_one] at H
  exact (by decide : Odd 5).pow_inj.mp (H.trans (one_pow _).symm)

lemma norm_den {r : ℂ} (hr : IsPrimitiveRoot r 5) : 1 ≤ ‖1-r‖ := by
  have h : (1-r)^4*(1+r)^2=5*r^3 := by linear_combination (r^2-3*r+1)*fivesum hr
  have he := congrArg Norm.norm h
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,norm_prim hr,one_pow,mul_one] at he
  have h2 := norm_add_le (1:ℂ) r
  rw [norm_one,norm_prim hr] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 : ‖(5:ℂ)‖=5 := by norm_num
  rw [h5] at he
  by_contra! hlt
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 4
  have := mul_le_mul h4 h3 (by positivity) (by positivity)
  linarith


open scoped ComplexConjugate

lemma mate_norm {r : ℂ} (hr : IsPrimitiveRoot r 5) : conj r = r^4 := by
  rw [← Complex.inv_eq_conj (norm_prim hr)]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ',hr.pow_eq_one])

lemma pair_norm (D : Data) {r : ℂ} (hr : IsPrimitiveRoot r 5) :
    ‖A D (r^4)‖ = ‖A D r‖ := by
  rw [← mate_norm hr,← Complex.norm_conj (A D r)]
  simp [A]

lemma spread (D : Data) {r : ℂ} (hr : IsPrimitiveRoot r 5) :
    (D.x.natAbs:ℝ) ≤ 2*‖(D.x:ℂ)-D.y*r‖ ∧
    ‖(D.x:ℂ)-D.y*r‖ ≤ 2*(D.x.natAbs:ℝ) := by
  have hn : ‖(D.x:ℂ)‖ = D.x.natAbs := by simp
  have hm : ‖(D.y:ℂ)‖ ≤ (D.x.natAbs:ℝ) := by
    rw [show ‖(D.y:ℂ)‖ = D.y.natAbs by simp]
    exact_mod_cast D.lt.le
  constructor
  · have u := norm_sub_le ((D.x:ℂ)-D.y*r) (r^2 * conj ((D.x:ℂ)-D.y*r))
    have hj : (D.x:ℂ)-D.y*r-r^2*conj ((D.x:ℂ)-D.y*r) = D.x*(1-r^2) := by
      rw [map_sub,map_mul,map_intCast,map_intCast,mate_norm hr]
      linear_combination D.y*r*hr.pow_eq_one
    rw [hj,norm_mul,hn,norm_mul,norm_pow,norm_prim hr,Complex.norm_conj,one_pow,one_mul] at u
    nlinarith [norm_den (at_two hr),Nat.cast_nonneg (α:=ℝ) D.x.natAbs]
  · apply (norm_sub_le _ _).trans
    rw [hn,norm_mul,norm_prim hr,mul_one,two_mul]
    gcongr

lemma arch_factor {r : ℂ} (hr : IsPrimitiveRoot r 5) :
    1/2 ≤ ‖1+r‖ ∧ ‖1+r‖ ≤ 13/8 := by
  have hu : (1+r)*(r+r^3) = -1 := by linear_combination fivesum hr
  have ht := congrArg Norm.norm hu
  rw [norm_mul,norm_neg,norm_one] at ht
  have h := norm_add_le r (r^3)
  rw [norm_pow,norm_prim hr,one_pow] at h
  have h2 := norm_sub_le r (r^3*(1+r))
  rw [show r-r^3*(1+r)=(1+r)^2 by linear_combination -fivesum hr,
    norm_pow,norm_mul,norm_pow,norm_prim hr,one_pow,one_mul] at h2
  constructor
  · nlinarith [norm_nonneg (1+r)]
  · nlinarith [sq_nonneg (‖1+r‖-13/8)]

lemma factor_ratio (D : Data) {r : ℂ} (hr : IsPrimitiveRoot r 5) :
    ‖A D r‖ ≤ 8*‖B D r‖ ∧ ‖B D r‖ ≤ 8*‖A D r‖ := by
  have hb : B D r = (1+r^4)*((D.x:ℂ)-D.y*r^2)/(1-r)^D.e := by
    have hne := (cyclo_units hr (by decide)).1.ne_zero
    have hd := sub_ne_zero.mpr (hr.ne_one (by decide)).symm
    rw [B,A,show 1-r^2=(1-r)*(1+r) by ring,mul_pow]
    field_simp
  rw [hb,A,norm_div,norm_div,norm_mul,← mul_div_assoc,← mul_div_assoc]
  have h := spread D hr
  have h' := spread D (at_two hr)
  have f := arch_factor (hr.pow_of_coprime 4 (by decide))
  constructor
  · apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    nlinarith [norm_nonneg ((D.x:ℂ)-D.y*r^2)]
  · apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    nlinarith [norm_nonneg ((D.x:ℂ)-D.y*r^2)]

lemma factor_prod (D : Data) {r : ℂ} (hr : IsPrimitiveRoot r 5) :
    (‖A D r‖ * ‖B D r‖)^2 ≤ (13/8:ℝ)^4 * (D.z.natAbs:ℝ)^5 := by
  have m := congrArg Norm.norm (prod_A D hr)
  have hh : (r^2)^4 = r^3 := by rw [← pow_mul,show 2*4=3+5 by decide,pow_add,hr.pow_eq_one,mul_one]
  rw [norm_mul,norm_mul,norm_mul, pair_norm D hr,← hh, pair_norm D (at_two hr), norm_pow,
    show ‖(D.z:ℂ)‖ = D.z.natAbs by simp] at m
  have f := arch_factor (hr.pow_of_coprime 4 (by decide))
  have g : ‖1+r‖ ^ D.e ≤ 13/8 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp D.he with h|h
    · norm_num [h]
    · rw [h,pow_one]; exact (arch_factor hr).2
  rw [B,norm_mul,norm_mul,norm_pow,← m]
  calc
    _ ≤ (‖A D r‖ * ((13/8 * (13/8)) * ‖A D (r^2)‖))^2 := by gcongr; exact f.2
    _ = _ := by ring


private lemma norm_sum {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (h : a ≤ 8*b ∧ b ≤ 8*a) (hm : (a*b)^2 ≤ (13/8:ℝ)^4*z^5) :
    log (√a + √b) ≤ log 2.95 + (1/8)*log (z^5) := by
  have hc : a+b ≤ (13/4)*√(a*b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  have he : (√a+√b)^2 ≤ (21/4)*√(a*b) := by
    rw [add_sq,sq_sqrt ha.le,sq_sqrt hb.le, mul_assoc (2:ℝ), ← sqrt_mul ha.le]
    linarith
  have ht := pow_le_pow_left₀ (sq_nonneg _) he 4
  rw [←pow_mul,mul_pow,show (√(a*b))^4=(a*b)^2 by
    rw [show 4=2*2 by decide,pow_mul,sq_sqrt (by positivity)]] at ht
  have hl : (√a+√b)^8 ≤ 2.95^8*z^5 := by nlinarith [show 0<z^5 by positivity]
  have H := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at H
  norm_num at H ⊢
  linarith

lemma archimedean (D : Data) {r : ℂ} (hr : IsPrimitiveRoot r 5) :
    four.arch (A D r) (B D r) ≤ log 2.95 + (1/8)*log (↑(D.z.natAbs^5) : ℝ) := by
  rw [arch,show four.d = 4 by simp [d,k,s,Shape.n];norm_num,
    show (2:ℝ)/4=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Nat.cast_pow]
  exact norm_sum (norm_pos_iff.mpr (nz D hr)) (norm_pos_iff.mpr (nzB D hr))
    (by exact_mod_cast Int.natAbs_pos.mpr (nzZ D)) (factor_ratio D hr) (factor_prod D hr)

end
end StrongFermat.Five
