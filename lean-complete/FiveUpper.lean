module

public import FiveGlobal

@[expose] public section
namespace StrongFermat.Five
open Real OAI.NumberTheory.Beal

theorem five_ratio_lower {x y z : ℤ} {e : ℕ} (he : e ≤ 1) (hlt : y.natAbs < x.natAbs)
    (h : x^5-y^5 = (x-y)*(5:ℤ)^e*z^5) :
    x.natAbs^4 ≤ 16*z.natAbs^5 := by
  have hn : x-y ≠ 0 := sub_ne_zero.mpr (by omega)
  have ht := Int.natAbs_add_le (x^5-y^5) (y^5)
  rw [sub_add_cancel, Int.natAbs_pow, Int.natAbs_pow] at ht
  have hs : (x^4-y^4).natAbs = x.natAbs^4-y.natAbs^4 := by
    have h1 : (x.natAbs : ℤ)^4 = x^4 := by
      rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 4)]
    have h2 : (y.natAbs : ℤ)^4 = y^4 := by
      rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 4)]
    rw [← h1,← h2,← Nat.cast_pow,← Nat.cast_pow,
        ← Nat.cast_sub (Nat.pow_le_pow_left hlt.le 4), Int.natAbs_natCast]
  have h₁ : (x-y).natAbs*x.natAbs^4 ≤ 2 * (x^5-y^5).natAbs := by
    have HH := Int.natAbs_sub_le (x^5-y^5) (y*(x^4-y^4))
    rw [show (x^5-y^5)-y*(x^4-y^4)=(x-y)*x^4 by ring,Int.natAbs_mul,Int.natAbs_pow,
        Int.natAbs_mul,hs,Nat.mul_sub_left_distrib,←pow_succ' y.natAbs] at HH
    have hh := Nat.mul_le_mul_right (x.natAbs^4) hlt.le
    rw [← pow_succ' x.natAbs] at hh
    norm_num only [show 4+1 = (5:ℕ) by decide] at HH hh
    omega
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hn)
  apply le_trans h₁
  rw [h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  have h₅ : (5:ℤ).natAbs^e ≤ 8 := by interval_cases e <;> decide
  calc
    _ ≤ 2 * ((x-y).natAbs * 8 * z.natAbs^5) := by gcongr
    _ = _ := by ring

/-- A height ceiling at exponent five using only the spectral theorem. -/
theorem five_upper (H : Spectral.SpectralInequality) (D : Data) : D.x.natAbs < 2^123 := by
  by_contra! hbig
  have hx : 0 < (D.x.natAbs:ℝ) := by exact_mod_cast (show 0<D.x.natAbs by omega)
  have hl : 123 * log 2 ≤ log (D.x.natAbs:ℝ) := by
    have hh := log_le_log (by positivity : (0:ℝ)<2^123)
      (by exact_mod_cast hbig : (2:ℝ)^123 ≤ D.x.natAbs)
    rw [Real.log_pow] at hh
    simpa using hh
  have ha : log 2.95 ≤ 1.082 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2.95/3)
    rw [Real.log_div (by norm_num) (by norm_num)] at hh
    linarith [Real.log_three_lt_d9]
  have hb : 0 ≤ log 2.95 := Real.log_nonneg (by norm_num)
  have h5 : log 5 ≤ 1.62 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<5^3) (by norm_num : (5:ℝ)^3 ≤ 2^7)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have he : D.x^5-D.y^5=(D.x-D.y)*(5:ℤ)^D.e*D.z^5 := by
    rw [← geom_sum₂_mul,D.eq]; ring
  have hv := five_ratio_lower D.he D.lt he
  have hv' : (D.x.natAbs:ℝ)^4 ≤ 2^4 * ((D.z.natAbs^5:ℕ):ℝ) := by exact_mod_cast hv
  have hz : ((D.z.natAbs^5:ℕ):ℝ) ≠ 0 := by
    intro heq
    rw [heq,mul_zero] at hv'
    exact (not_lt.mpr hv') (by positivity)
  have hh := Real.log_le_log (by positivity) hv'
  rw [Real.log_mul (by norm_num) hz,Real.log_pow,Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh hl
  have ht := global_bound D H (by linarith [Real.log_two_gt_d9, Real.log_two_lt_d9])
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end StrongFermat.Five
#print axioms StrongFermat.Five.five_upper
