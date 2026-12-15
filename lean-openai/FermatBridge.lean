module

public import IntervalGlobal
public import StrongFermat
public import OAI.NumberTheory.Beal.Cyclic.Bridge
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.PrimitiveSum
import OAI.NumberTheory.Beal.Numerics

/-!
A short application of the cyclic fibre estimate to primitive sums with
an exceptional factor. Adapted from the method of OpenAI, openai/math,
commit d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/Beal/Cyclic/Rational.lean, lines 53–113.
Here the low orders in the third term are unrestricted provided their
support divides an auxiliary integer M. The cost is at most 5/6 log M.

The numerical proof pattern also adapts Cyclic/FiberNumbers.lean.
The interval endpoint is now 3. This file checks the rate 0.464 and expense 2.861.
The only external mathematical premise at the spectral endpoint is SpectralInequality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace StrongFermatBridge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.IntervalFiber Real

private lemma d_six : six.d = 6 := by simp [d, k, s, Shape.n]; norm_num

private lemma expense_six : six.expense 1 ≤ 2.861 := by
  simp [expense, s, Shape.delta, Shape.e, d, k, Shape.n, budget, q, totalLoss]
  beal_num

private lemma valid_eleven : six.Valid 11 0.464 := by
  constructor <;> simp [unitGain, q, minM, s, Shape.score, Shape.weightLog, same, cap] <;> beal_num

private lemma pays_tax (p : Nat.Primes) {L M : ℕ} {S : ℤ}
    (hL : 0 < L) (absS : S.natAbs = L) (hM : 0 < M)
    (low : ∀ l : ℕ, Nat.Prime l → l ∣ L → L.factorization l < 6 → l ∣ M) :
    six.Pays (S : PadicAlgCl p.val) (L.factorization p.val)
      (5/6 * M.factorization p.val) := by
  have one : JExact (S : PadicAlgCl p.val) (L.factorization p.val)
      ((L.factorization p.val : ℝ)-1) := by
    rw [Nat.factorization_def _ p.property, ← absS]
    exact .intCast (by omega)
  refine ⟨by positivity, one, ?_⟩
  rw [d_six]
  by_cases hp : p.val ∣ L
  · have H : 6 ≤ 5 * M.factorization p.val + L.factorization p.val := by
      by_cases h : L.factorization p.val < 6
      · have := p.property.factorization_pos_of_dvd hM.ne' (low p.val p.property hp h)
        have := p.property.factorization_pos_of_dvd hL.ne' hp
        omega
      · omega
    have H' : (6 : ℝ) ≤ 5 * M.factorization p.val + L.factorization p.val := by
      exact_mod_cast H
    exact one.mono (by linarith only [H'])
  · have unit := (JBound.intCast S).exact
      (show VExact p.val (S : PadicAlgCl p.val) 0 by
        simpa [Nat.factorization_eq_zero_of_not_dvd hp] using one.val)
    rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero]
    exact unit.mono (by have := Nat.cast_nonneg (α := ℝ) (M.factorization p.val); linarith)

private lemma top {T U V : ℕ} (ht : 0 < T) (hu : 0 < U) (hle : max U V ≤ 2*T) :
    log ((U : ℝ) ^ (2 / six.d) + (V : ℝ) ^ (2 / six.d)) ≤
      log 2 + (1/3)*(log 2 + log T) := by
  rw [d_six, show (2:ℝ)/6 = 1/3 by norm_num,
      ← log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (T:ℝ) ≠ 0),
      ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
  apply log_le_log (by positivity)
  rw [two_mul]
  obtain ⟨u,v⟩ := max_le_iff.mp hle
  gcongr
  · exact_mod_cast u
  · exact_mod_cast v

private theorem weighted {j : ℝ} {a : ℕ}
    (global : Global Shape.Local) (T U V M : ℕ) (h : PrimitiveSum T U V)
    (good : six.Valid a j)
    (ht : Full a T) (hu : Full 6 U) (hM : 0 < M)
    (hv : ∀ p : ℕ, Nat.Prime p → p ∣ V → V.factorization p < 6 → p ∣ M)
    (hlarge : 9 ≤ (1/3 : ℝ) * log T) (hle : max U V ≤ 2*T) :
    j * log T - (5/6)*log M ≤ log 2 + (1/3)*(log 2 + log T) + 2.861 := by
  have H : ∃ X Y : ℤ, X.natAbs = U ∧ Y.natAbs = V ∧ X - Y = T := by
    rcases h.eqn with e|e|e
    · exact ⟨U, -(V:ℤ), by omega⟩
    · exact ⟨U, V, by omega⟩
    · exact ⟨-(U:ℤ), -(V:ℤ), by omega⟩
  obtain ⟨X,Y,absX,absY,diff⟩ := H
  have fam : six.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by have := h.b_pos; omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by have := h.c_pos; omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by have := h.a_pos; omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, by simp, by simp⟩
  have big : 9 ≤ log 2 + (1/3)*(log 2 + log T) := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    linarith
  refine le_trans (bound global good fam
    (((HasPrimeSum.factorization T).const_mul j).sub
      ((HasPrimeSum.factorization M).const_mul (5/6))) big ?_ ?_)
    (add_le_add le_rfl (by simpa using expense_six))
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top h.a_pos h.b_pos hle
  · intro p σ
    rw [map_intCast, map_intCast]
    have inp : six.Input a j (X : PadicAlgCl p.val) Y
        (j * T.factorization p.val - (5/6) * M.factorization p.val) := by
      refine .mk (t := (T.factorization p.val : ℝ))
        (pays_tax p h.b_pos absX hM (fun l pl hl bad => False.elim ((hu l pl hl).not_gt bad)))
        (pays_tax p h.c_pos absY hM hv) ?_ ?_ ?_ (by positivity) le_rfl
      · rw [← Nat.cast_min, ← Finsupp.inf_apply, ← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne',
          h.bc.gcd_eq_one]
        simp
      · rw [← Int.cast_sub, diff, Int.cast_natCast, Nat.factorization_def _ p.property]
        exact .natCast h.a_pos.ne'
      · by_cases d : p.val ∣ T
        · exact .inr (Nat.cast_le.mpr (ht _ p.property d))
        · simp [Nat.factorization_eq_zero_of_not_dvd d]
    exact ⟨fun _ => _, fun _ => inp, by simp⟩


theorem tax_bound_eleven (global : Global Shape.Local)
    (T U V M : ℕ) (h : PrimitiveSum T U V)
    (ht : Full 11 T) (hu : Full 6 U) (hM : 0 < M)
    (hv : ∀ p : ℕ, Nat.Prime p → p ∣ V → V.factorization p < 6 → p ∣ M)
    (hlarge : 9 ≤ (1/3 : ℝ) * log T) (hle : max U V ≤ 2*T) :
    0.464 * log T - (5/6)*log M ≤ log 2 + (1/3)*(log 2 + log T) + 2.861 := by
    exact weighted global T U V M h (show six.Valid (11 : ℕ) 0.464 by exact_mod_cast valid_eleven) ht hu hM hv hlarge hle

theorem heightInput (global : Global Shape.Local) : StrongFermat.HeightInput := by
  intro T U V M h ht hu hM hv hlarge hle
  exact tax_bound_eleven global T U V M
    ⟨h.tpos, h.upos, h.vpos, h.tu, h.uv, h.tv, h.sum⟩ ht hu hM hv hlarge hle

theorem heightFromSpectral (H : Spectral.SpectralInequality) :
    StrongFermat.HeightInput :=
  heightInput (global_of_spectral H localBridge)

end StrongFermatBridge
end
#print axioms StrongFermatBridge.tax_bound_eleven
#print axioms StrongFermatBridge.heightFromSpectral
