module

public import FivePlace
public import FiveArch
public import FermatBridge
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.SelectiveFiber Real Polynomial
namespace StrongFermat.Five
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma exp4 : four.expense 4 ≤ 3.406 := by
  simp [expense, s, Shape.delta, Shape.e, d, k, Shape.n, budget, q, totalLoss]
  beal_num

private lemma valid : four.Valid 5 0.5675 := by
  constructor <;> simp [unitGain, q, minM, s, Shape.score, Shape.weightLog, same, cap] <;> beal_num

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

omit [CharZero K] in
lemma orbit {r : K} (hr : IsPrimitiveRoot r 5) (i : Fin 4) :
    IsPrimitiveRoot (r^(i.val+1)) 5 := by
  exact hr.pow_of_coprime _ (by fin_cases i <;> decide)

lemma naturalA (D : Data) (σ : K →+* L) (r : K) :
    σ (A D r) = A D (σ r) := by simp [A]

lemma naturalB (D : Data) (σ : K →+* L) (r : K) :
    σ (B D r) = B D (σ r) := by simp [B,naturalA]

lemma global_bound (D : Data) (H : Spectral.SpectralInequality)
    (big : 9 ≤ log 2.95 + (1/8)*log (↑(D.z.natAbs^5) : ℝ)) :
    (0.5675/4:ℝ) * log (↑(D.z.natAbs^5) : ℝ) - (3/4) * log 5 ≤
      log 2.95 + (1/8)*log (↑(D.z.natAbs^5) : ℝ) + 3.406 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (cyclotomic 5 Qbar)
    (degree_cyclotomic_pos 5 Qbar (by decide)).ne.symm
  have hroot : IsPrimitiveRoot r 5 := isRoot_cyclotomic_iff.mp hr
  have fam : four.Family (fun i : Fin 4 => A D (r^(i.val+1))) (fun i => B D (r^(i.val+1))) := by
    refine ⟨fun i => nz D (orbit hroot i), fun i => nzB D (orbit hroot i), ?_, by simp, ?_⟩
    · intro i
      rw [← sub_ne_zero,triple D (orbit hroot i)]
      exact nzC D (orbit hroot i)
    intro σ i
    have hσ := (orbit hroot i).map_of_injective σ.injective
    obtain ⟨n,hn,he⟩ := hroot.eq_pow_of_pow_eq_one hσ.pow_eq_one
    have hn' : 0<n := by
      by_contra! hz
      rw [show n=0 by omega,pow_zero] at he
      exact hσ.ne_one (by decide) he.symm
    refine ⟨⟨n-1,by omega⟩,?_⟩
    rw [map_div₀,naturalA,naturalB,←he]
    simp [Nat.sub_add_cancel hn']
  refine le_trans (bound (global_of_spectral H localBridge) valid fam
    (((HasPrimeSum.factorization (D.z.natAbs^5)).const_mul (0.5675/4)).sub
      ((HasPrimeSum.one (by decide : Nat.Prime 5)).const_mul (3/4))) big ?_ ?_)
    (add_le_add le_rfl (by simpa using exp4))
  · intro σ i
    rw [naturalA,naturalB]
    exact archimedean D ((orbit hroot i).map_of_injective σ.injective)
  · intro p σ
    have hσ := hroot.map_of_injective σ.injective
    refine ⟨fun i => 0.5675 * padVal (p := p) (A D (((σ r)^(i.val+1))^3)) - cost p,?_,?_⟩
    · intro i
      rw [naturalA,naturalB,map_pow]
      exact one_input D (orbit hσ i)
    · rw [Finset.sum_sub_distrib,← Finset.mul_sum,valuation_sum D hσ,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold mult cost
      push_cast
      split <;> exact le_of_eq (by ring)
end
end StrongFermat.Five
#print axioms StrongFermat.Five.global_bound
