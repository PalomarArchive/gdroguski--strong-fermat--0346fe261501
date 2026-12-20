module

public import SelectiveGlobal
public import FermatBridge
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section

/-!
For the seventh power, put the powered part of the difference on the
gain side of the estimate. The two other terms are already seventh powers.
The linear factor can be ignored by using the inactive bound at other places.
The local estimates are adapted from FermatBridge.lean.
-/
namespace StrongFermat
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.SelectiveFiber Real

private lemma d_six : six.d = 6 := by simp [d, k, s, Shape.n]; norm_num

private lemma expense_six : six.expense 1 ≤ 2.861 := by
  simp [expense, s, Shape.delta, Shape.e, d, k, Shape.n, budget, q, totalLoss]
  beal_num

private lemma valid_seven : six.Valid 7 0.455 := by
  constructor <;> simp [unitGain, q, minM, s, Shape.score, Shape.weightLog, same, cap] <;> beal_num

private theorem pay_seven (p : Nat.Primes) (z : ℤ) (hz : z ≠ 0) :
    six.Pays ((z^7 : ℤ) : PadicAlgCl p.val) ((z.natAbs^7).factorization p.val) 0 := by
  have one : JExact ((z^7:ℤ) : PadicAlgCl p.val) ((z.natAbs^7).factorization p.val)
      ((((z.natAbs^7).factorization p.val) : ℝ)-1) := by
    rw [← Int.natAbs_pow, Nat.factorization_def _ p.property]
    exact .intCast (pow_ne_zero _ hz)
  refine ⟨by positivity, one, ?_⟩
  rw [d_six]
  by_cases hd : p.val ∣ z.natAbs^7
  · have H : 6 ≤ (z.natAbs^7).factorization p.val :=
      full_power (Int.natAbs_pos.mpr hz) (by decide : 6 ≤ 7) _ p.property hd
    exact one.mono (by linarith only [show (6:ℝ) ≤ (z.natAbs^7).factorization p.val by exact_mod_cast H])
  · have unit := (JBound.intCast (p := p.val) (z^7)).exact
      (show VExact p.val ((z^7:ℤ) : PadicAlgCl p.val) 0 by
        simpa only [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero] using one.val)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero]
    exact unit.mono (by norm_num)

/-- Height inequality for a seventh-power divisor of a primitive difference. -/
theorem seven_spectral_bound (H : Spectral.SpectralInequality)
    {x y z : ℤ} (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (cop : x.natAbs.Coprime y.natAbs) (div : z^7 ∣ x^7-y^7)
    (large : 9 ≤ (7/3:ℝ)*log x.natAbs) :
    (0.455:ℝ) * log (↑(z.natAbs^7) : ℝ) ≤ log 2 + (7/3)*log x.natAbs + 2.861 := by
  have hx : x ≠ 0 := by omega
  have hx0 : 0 < (x.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hx
  have hne : x^7 ≠ y^7 := by
    intro he
    have hh := congrArg Int.natAbs he
    rw [Int.natAbs_pow,Int.natAbs_pow] at hh
    exact (Nat.pow_lt_pow_left hlt (by decide : 7 ≠ 0)).ne hh.symm
  have nz := sub_ne_zero.mpr hne
  have hz : z ≠ 0 := by rintro rfl; simp [nz] at div
  have fam : six.Family (fun _ : Unit => ((x^7:ℤ) : Qbar)) (fun _ => ((y^7:ℤ) : Qbar)) := by
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, by simp, by simp⟩
    · exact_mod_cast (pow_ne_zero 7 hx)
    · exact_mod_cast (pow_ne_zero 7 hy)
    · exact_mod_cast hne
  have big : 9 ≤ log 2 + (7/3)*log x.natAbs := by linarith [log_two_gt_d9]
  have gg := global_of_spectral H localBridge
  refine le_trans (bound gg valid_seven fam
    ((HasPrimeSum.factorization (z.natAbs^7)).const_mul 0.455) big ?_ ?_)
    (add_le_add le_rfl (by simpa using expense_six))
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, d_six, Int.natAbs_pow, Int.natAbs_pow]
    have h₁ : ((x.natAbs^7:ℕ):ℝ) ^ ((2:ℝ)/6) = (x.natAbs:ℝ) ^ ((7:ℝ)/3) := by
      rw [Nat.cast_pow,← Real.rpow_natCast_mul hx0.le]
      norm_num
    have h₂ : (((y.natAbs^7:ℕ):ℝ) ^ ((2:ℝ)/6)) ≤ (x.natAbs:ℝ) ^ ((7:ℝ)/3) := by
      rw [← h₁]
      gcongr
    rw [h₁,← Real.log_rpow hx0, ← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by rw [two_mul]; gcongr)
  · intro p σ
    rw [map_intCast,map_intCast]
    have dv : z.natAbs^7 ∣ (x^7-y^7).natAbs := by rw [← Int.natAbs_pow]; exact Int.natAbs_dvd_natAbs.mpr div
    have le : (z.natAbs^7).factorization p.val ≤ (x^7-y^7).natAbs.factorization p.val :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hz))
        (Int.natAbs_ne_zero.mpr nz)).mpr dv p.val
    have inp : six.Input 7 0.455 ((x^7:ℤ) : PadicAlgCl p.val) ((y^7:ℤ) : PadicAlgCl p.val)
        (0.455 * (z.natAbs^7).factorization p.val) := by
      refine .mk (t := ((x^7-y^7).natAbs.factorization p.val : ℝ))
        (pay_seven p x hx) (pay_seven p y hy) ?_ ?_ ?_ le_rfl ?_
      · rw [← Nat.cast_min, ← Finsupp.inf_apply, ← Nat.factorization_gcd
          (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hx)) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hy)),
          (cop.pow 7 7).gcd_eq_one]
        simp
      · rw [← Int.cast_sub, Nat.factorization_def _ p.property]
        exact .intCast nz
      · by_cases d : p.val ∣ z.natAbs^7
        · exact .inr (by exact_mod_cast (full_power (Int.natAbs_pos.mpr hz) (le_refl 7)
            _ p.property d).trans le)
        · exact .inl (by rw [Nat.factorization_eq_zero_of_not_dvd d]; norm_num)
      · rw [sub_zero]
        gcongr
    exact ⟨fun _ => _, fun _ => inp, by simp⟩

end StrongFermat
#print axioms StrongFermat.seven_spectral_bound
