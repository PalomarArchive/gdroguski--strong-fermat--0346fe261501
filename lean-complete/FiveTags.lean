module

public import FiveLocal

@[expose] public section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.SelectiveFiber
namespace StrongFermat.Five
noncomputable section

variable {p : Nat.Primes}

def mult (D : Data) (p : Nat.Primes) : ℝ := ((D.z.natAbs^5).factorization p.val : ℝ)

def tagged (D : Data) (p : Nat.Primes) (z : PadicAlgCl p.val) (v : ℝ) : Prop :=
  (v = 0 ∨ v = mult D p) ∧ JExact z v (v-1) ∧ (v = 0 → JExact z 0 (0-cost p))

lemma mult_ge (D : Data) (p : Nat.Primes) : mult D p = 0 ∨ 5 ≤ mult D p := by
  by_cases hh : p.val ∣ D.z.natAbs^5
  · right
    unfold mult
    exact_mod_cast full_power (Int.natAbs_pos.mpr (nzZ D)) (show 5 ≤ 5 by decide) p.val p.property hh
  · exact Or.inl (by unfold mult; rw [Nat.factorization_eq_zero_of_not_dvd hh,Nat.cast_zero])

lemma z5 (D : Data) (p : Nat.Primes) :
    JExact ((D.z:PadicAlgCl p.val)^5) (mult D p) (mult D p-1) := by
  simpa [mult] using (D_jet D p).pow_loss 5

lemma tagA (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    ∃ a : ℝ, tagged D p (A D r) a := by
  have ha := good_A D hr
  by_cases hm : ‖A D r‖ = 1
  · refine ⟨0,Or.inl rfl,(ha.unit hm).mono ?_,fun _ => ha.unit hm⟩
    linarith [cost_le p]
  have hl := lt_of_le_of_ne ha.small hm
  have h4 := hr.pow_of_coprime 4 (by decide)
  have hmul := prod_A D hr
  have hrest := ((good_A D (at_two hr)).mul (good_A D (at_three hr))).mul (good_A D h4)
  have hsplit : A D r * (A D (r^2)* A D (r^3)* A D (r^4)) = (D.z:PadicAlgCl p.val)^5 := by
    simpa [mul_assoc] using hmul
  have hpos : mult D p ≠ 0 := by
    intro he
    have hh := (z5 D p).val
    rw [he,VExact,neg_zero,Real.rpow_zero,← hsplit,norm_mul] at hh
    exact (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hrest.small) hl).ne hh
  have h5 : p.val ≠ 5 := by
    intro he
    apply hpos
    rw [mult,he,Nat.factorization_eq_zero_of_not_dvd (mt
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow) (no5 D)),Nat.cast_zero]
  have hn : ∀ i : ℕ, 1 < i → i < 5 → r ^ i ≠ r := by
    intro i hi hu h
    exact hi.ne' (hr.pow_inj hu (by decide : 1 < 5) (by rwa [pow_one]))
  have hunit := hrest.unit (by
    simp only [norm_mul, isolated D hr (at_two hr) (hn 2 (by decide) (by decide)) h5 hl,
      isolated D hr (at_three hr) (hn 3 (by decide) (by decide)) h5 hl,
      isolated D hr h4 (hn 4 (by decide) (by decide)) h5 hl, one_mul])
  have hu := hunit.mono (show (0:ℝ)-1 ≤ 0-cost p by linarith [cost_le p])
  have H := (z5 D p).div_loss hu
  rw [← hsplit,mul_div_cancel_right₀ _ hu.val.ne,sub_zero] at H
  exact ⟨mult D p, Or.inr rfl,H, fun h => False.elim (hpos h)⟩

lemma tag_mul {D : Data} {x y : PadicAlgCl p.val} {a : ℝ}
    (hx : JExact x 0 (0-cost p)) (h : tagged D p y a) : tagged D p (x*y) a := by
  refine ⟨h.1,?_,fun ha => ?_⟩
  · simpa only [zero_add] using (hx.mono
      (show (0:ℝ)-1 ≤ 0-cost p by linarith [cost_le p])).mul_loss h.2.1
  · simpa only [zero_add] using hx.mul_loss (h.2.2 ha)

lemma tag_pay {D : Data} {x : PadicAlgCl p.val} {a : ℝ}
    (h : tagged D p x a) : four.Pays x a (cost p) := by
  have hn : a = 0 ∨ 5 ≤ a := by
    rcases h.1 with h1|h1
    · exact Or.inl h1
    · rw [h1];exact mult_ge D p
  refine ⟨by rcases hn with h1|h1 <;> linarith, h.2.1,?_⟩
  rcases hn with h1|h1
  · simpa only [h1,zero_div,add_zero] using h.2.2 h1
  · rw [show four.d = 4 by simp [d,k,s,Shape.n];norm_num]
    exact h.2.1.mono (by linarith [cost_nn p])

end
end StrongFermat.Five
