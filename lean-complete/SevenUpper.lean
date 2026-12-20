module

public import SevenBound

@[expose] public section
namespace StrongFermat
open Real OAI.NumberTheory.Beal

theorem seven_ratio_lower {x y z : ℤ} {e : ℕ} (he : e ≤ 1) (hlt : y.natAbs < x.natAbs)
    (h : x^7-y^7 = (x-y)*(7:ℤ)^e*z^7) :
    x.natAbs^6 ≤ 16*z.natAbs^7 := by
  have hn : x-y ≠ 0 := sub_ne_zero.mpr (by omega)
  have ht := Int.natAbs_add_le (x^7-y^7) (y^7)
  rw [sub_add_cancel, Int.natAbs_pow, Int.natAbs_pow] at ht
  have hs : (x^6-y^6).natAbs = x.natAbs^6-y.natAbs^6 := by
    have h1 : (x.natAbs : ℤ)^6 = x^6 := by
      rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 6)]
    have h2 : (y.natAbs : ℤ)^6 = y^6 := by
      rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 6)]
    rw [← h1,← h2,← Nat.cast_pow,← Nat.cast_pow,
        ← Nat.cast_sub (Nat.pow_le_pow_left hlt.le 6), Int.natAbs_natCast]
  have h₁ : (x-y).natAbs*x.natAbs^6 ≤ 2 * (x^7-y^7).natAbs := by
    have HH := Int.natAbs_sub_le (x^7-y^7) (y*(x^6-y^6))
    rw [show (x^7-y^7)-y*(x^6-y^6)=(x-y)*x^6 by ring,Int.natAbs_mul,Int.natAbs_pow,
        Int.natAbs_mul,hs,Nat.mul_sub_left_distrib,←pow_succ' y.natAbs] at HH
    have hh := Nat.mul_le_mul_right (x.natAbs^6) hlt.le
    rw [← pow_succ' x.natAbs] at hh
    norm_num only [show 6+1 = (7:ℕ) by decide] at HH hh
    omega
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hn)
  apply le_trans h₁
  rw [h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  have h₇ : (7:ℤ).natAbs^e ≤ 8 := by interval_cases e <;> decide
  calc
    _ ≤ 2 * ((x-y).natAbs * 8 * z.natAbs^7) := by gcongr
    _ = _ := by ring

/-- An effective height cutoff for the seventh case, with no geometric input. -/
theorem seven_upper (H : Spectral.SpectralInequality)
    {x y z : ℤ} {e : ℕ} (he : e ≤ 1) (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (cop : x.natAbs.Coprime y.natAbs)
    (h : x^7-y^7 = (x-y)*(7:ℤ)^e*z^7) : x.natAbs < 2^20 := by
  by_contra! hbig
  have hx : 0 < (x.natAbs:ℝ) := by exact_mod_cast (show 0<x.natAbs by omega)
  have hl : 20 * log 2 ≤ log (x.natAbs:ℝ) := by
    have h20 := log_le_log (by norm_num : (0:ℝ)<2^20)
      (by exact_mod_cast hbig : (2:ℝ)^20 ≤ x.natAbs)
    rw [Real.log_pow] at h20
    simpa using h20
  have ht := seven_spectral_bound H hy hlt cop (z:=z)
    (by rw [h]; exact dvd_mul_left _ _) (by linarith [Real.log_two_gt_d9])
  have hv := seven_ratio_lower he hlt h
  have hv' : (x.natAbs:ℝ)^6 ≤ 2^4 * ((z.natAbs^7:ℕ):ℝ) := by exact_mod_cast hv
  have hz : ((z.natAbs^7:ℕ):ℝ) ≠ 0 := by
    intro heq
    rw [heq,mul_zero] at hv'
    exact (not_lt.mpr hv') (by positivity)
  have hh := Real.log_le_log (by positivity) hv'
  rw [Real.log_mul (by norm_num) hz,Real.log_pow,Real.log_pow] at hh
  norm_num at hh hl ht
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end StrongFermat
#print axioms StrongFermat.seven_upper
