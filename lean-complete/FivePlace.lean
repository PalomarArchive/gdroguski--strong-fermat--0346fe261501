module

public import FiveTags

@[expose] public section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.SelectiveFiber
namespace StrongFermat.Five
noncomputable section
variable {p : Nat.Primes}

lemma unitB (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    JExact ((1+r^4)*(1+r)^D.e) 0 (0-cost p) := by
  have H := root_good hr
  apply ((good.one.add (H.pow 4)).mul ((good.one.add H).pow D.e)).unit
  rw [norm_mul,norm_pow,(norm_factor hr).1, (norm_factor (hr.pow_of_coprime 4 (by decide))).1]
  simp

lemma unitC (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    JExact (-r^4*(1+r+r^2)^D.e) 0 (0-cost p) := by
  have H := root_good hr
  apply ((H.pow 4).neg.mul (((good.one.add H).add (H.pow 2)).pow D.e)).unit
  rw [norm_mul,norm_neg,norm_pow,norm_pow,(norm_factor hr).2,norm_root hr]
  simp

lemma one_input (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    four.Input 5 0.5675 (A D r) (B D r)
      (0.5675 * padVal (p := p) (A D (r^3)) - cost p) := by
  obtain ⟨a,ha⟩ := tagA D hr
  obtain ⟨b,hb⟩ := tagA D (at_two hr)
  obtain ⟨c,hc⟩ := tagA D (at_three hr)
  have hc' := tag_mul (unitC D hr) hc
  rw [hc.2.1.padVal]
  have hnon := (tag_pay ha).nonneg
  have hnon' := (tag_pay hb).nonneg
  refine .mk (t := c) (tag_pay ha) (tag_pay (tag_mul (unitB D hr) hb)) ?_ ?_ ?_
    (cost_nn p) le_rfl
  · have H := ha.2.1.mul hb.2.1
    have le : a+b ≤ mult D p := by
      have hh := vExact_padVal (nz D (hr.pow_of_coprime 4 (by decide)))
      have q := (hc.2.1.val.bound_iff.mp (show JBound _ _ _ from good_A D (at_three hr)).val)
      have q' := hh.bound_iff.mp (show JBound _ _ _ from good_A D (hr.pow_of_coprime 4 (by decide))).val
      have he := (H.val.mul hc.2.1.val).mul hh
      rw [prod_A D hr] at he
      linarith only [q,q',he.unique (z5 D p).val]
    rcases ha.1 with h|h <;> rcases hb.1 with k|k <;> rw [min_eq_iff] <;> grind
  · rw [triple D hr];exact hc'.2.1
  · have hk : c = 0 ∨ 5 ≤ c := by
      rcases hc.1 with h|h
      · exact Or.inl h
      · rw [h];exact mult_ge D p
    rcases hk with h|h
    · exact Or.inl (by rw [h]; linarith)
    · exact Or.inr h

lemma valuation_sum (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    ∑ i : Fin 4, padVal (p := p) (A D ((r^(i.val+1))^3)) = mult D p := by
  obtain ⟨a,ha⟩ := tagA D hr
  obtain ⟨b,hb⟩ := tagA D (at_two hr)
  obtain ⟨c,hc⟩ := tagA D (at_three hr)
  obtain ⟨d,hd⟩ := tagA D (hr.pow_of_coprime 4 (by decide))
  have he := ((ha.2.1.val.mul hb.2.1.val).mul hc.2.1.val).mul hd.2.1.val
  rw [prod_A D hr] at he
  have h₆ : r^6=r := by rw [show 6=5+1 by decide, pow_succ,hr.pow_eq_one,one_mul]
  have h₉ : r^9=r^4 := by rw [show 9=5+4 by decide,pow_add,hr.pow_eq_one,one_mul]
  have h₁₂ : r^12=r^2 := by rw [show 12=5+5+2 by decide,pow_add,pow_add,hr.pow_eq_one,one_mul,one_mul]
  norm_num [Fin.sum_univ_succ, ← pow_mul, h₆,h₉,h₁₂]
  rw [ha.2.1.padVal,hb.2.1.padVal,hc.2.1.padVal,hd.2.1.padVal]
  linarith only [he.unique (z5 D p).val]

end
end StrongFermat.Five
