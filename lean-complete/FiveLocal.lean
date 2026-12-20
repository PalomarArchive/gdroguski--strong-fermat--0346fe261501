module

public import FiveFactors
public import Centers

@[expose] public section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace StrongFermat.Five
noncomputable section

variable {p : Nat.Primes}

def rawCost (p : Nat.Primes) : ℝ := if p.val = 5 then 1 else 0
def cost (p : Nat.Primes) : ℝ := if p.val = 5 then 3/4 else 0
lemma cost_nn (p : Nat.Primes) : 0 ≤ cost p := by unfold cost; split <;> norm_num
lemma cost_le (p : Nat.Primes) : cost p ≤ 1 := by unfold cost; split <;> norm_num

def good (p : Nat.Primes) (z : PadicAlgCl p.val) : Prop := JBound z 0 (0-cost p)

lemma good.mul {a b : PadicAlgCl p.val} (ha : good p a) (hb : good p b) : good p (a*b) := by
  simpa only [good, zero_add] using JBound.mul_loss ha hb

lemma good.add {a b : PadicAlgCl p.val} (ha : good p a) (hb : good p b) : good p (a+b) :=
  JBound.add ha hb

lemma good.neg {a : PadicAlgCl p.val} (ha : good p a) : good p (-a) :=
  JBound.neg ha

lemma good.one : good p 1 := JExact.one.bound.mono le_rfl (by linarith [cost_nn p])

lemma good.int (z : ℤ) : good p z := (JBound.intCast z).mono le_rfl (by linarith [cost_nn p])

lemma good.pow {a : PadicAlgCl p.val} (ha : good p a) (n : ℕ) : good p (a^n) := by
  induction n with
  | zero => rw [pow_zero];exact good.one
  | succ n ih => rw [pow_succ];exact ih.mul ha

lemma good.small {a : PadicAlgCl p.val} (ha : good p a) : ‖a‖ ≤ 1 := by
  have H := (show JBound a 0 (0-cost p) from ha).val
  simpa [VBound] using H

lemma good.unit {a : PadicAlgCl p.val} (ha : good p a) (h : ‖a‖ = 1) :
    JExact a 0 (0-cost p) :=
  JBound.exact ha (by simpa [VExact] using h)

lemma v5 (p : Nat.Primes) : VExact p.val ((5:ℕ) : PadicAlgCl p.val) (rawCost p) := by
  have h : (padicValNat p.val 5 : ℝ) = rawCost p := by
    rw [← Nat.factorization_def _ p.property, Nat.Prime.factorization (by decide : Nat.Prime 5)]
    simp [Finsupp.single_apply, rawCost,eq_comm]
  rw [← h]
  exact VExact.natCast (by decide)

lemma rawRootJ {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) : JExact r 0 (0-rawCost p) := by
  have h : JExact (r^5) 0 (0-0) := by rw [hr.pow_eq_one,sub_zero]; exact JExact.one
  simpa using h.of_pow (v5 p)

lemma norm_root {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) : ‖r‖ = 1 := by
  simpa [VExact] using (rawRootJ hr).val


private lemma unit_plus {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) : ‖1+r‖ = 1 := by
  have H (i : ℕ) : ‖r^i‖ = 1 := by rw [norm_pow,norm_root hr,one_pow]
  have hl := IsUltrametricDist.norm_add_le_max (1:PadicAlgCl p.val) r
  have hm := IsUltrametricDist.norm_add_le_max r (r^3)
  rw [norm_one,norm_root hr,max_self] at hl
  rw [norm_root hr, H,max_self] at hm
  have he : (1+r)*(r+r^3) = -1 := by linear_combination fivesum hr
  have hp := congrArg Norm.norm he
  rw [norm_mul,norm_neg,norm_one] at hp
  exact le_antisymm hl (by nlinarith [norm_nonneg (1+r)])

/-- A fifth root has cost only 3/4 at five. Apply the jet bound
to the fourth power of the uniformizer and extract its fourth root. -/
lemma rootJ {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) : JExact r 0 (0-cost p) := by
  have raw := rawRootJ hr
  by_cases h5 : p.val = 5
  · have u : JExact (1+r) 0 (0-1) := by
      have hh := raw.bound
      rw [rawCost,ite_eq_left h5] at hh
      exact ((JExact.one.bound.mono le_rfl (show (0:ℝ)-1 ≤ 0 by norm_num)).add hh).exact
        (by simpa [VExact] using unit_plus hr)
    rw [rawCost,ite_eq_left h5] at raw
    have H5 : JExact ((5:ℕ):PadicAlgCl p.val) 1 (1-1) := by
      have V := v5 p
      rw [rawCost,ite_eq_left h5] at V
      exact ⟨V,fun j => by simpa using (JBound.intCast (p:=p.val) (5:ℤ)).der j⟩
    have rr : JExact (r^3) 0 (0-1) := by simpa using raw.pow_loss 3
    have uv : JExact ((1+r)^2) 0 (0-1) := by simpa using u.pow_loss 2
    have v : JExact ((1-r)^4) 1 (1-1) := by
      have he : (1-r)^4*(1+r)^2=5*r^3 := by linear_combination (r^2-3*r+1)*fivesum hr
      rw [(eq_div_iff (pow_ne_zero 2 u.val.ne)).mpr he]
      simpa using (H5.mul_loss rr).div_loss uv
    have V4 : VExact p.val ((4:ℕ):PadicAlgCl p.val) 0 := by
      have ht := VExact.natCast (p:=p.val) (by decide : (4:ℕ) ≠ 0)
      rw [← Nat.factorization_def _ p.property,Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p.val ∣ 4 by rw [h5]; decide), Nat.cast_zero] at ht
      exact ht
    have h := (v.of_pow V4).bound
    norm_num at h
    have ww := (JExact.one.bound.mono le_rfl (by norm_num : (0:ℝ)-3/4 ≤ 0)).sub
        (h.mono (by norm_num) (by norm_num))
    rw [sub_sub_cancel] at ww
    rw [cost, ite_eq_left h5]
    exact ww.exact raw.val
  · simpa [cost,rawCost,h5] using raw

lemma root_good {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) : good p r :=
  (rootJ hr).bound

lemma norm_factor {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    ‖1+r‖ = 1 ∧ ‖1+r+r^2‖ = 1 := by
  have hu := unit_plus hr
  exact ⟨hu, by
    rw [show 1+r+r^2 = -(r^3*(1+r)) by linear_combination fivesum hr,
        norm_neg,norm_mul,norm_pow,norm_root hr,hu]
    norm_num⟩

lemma norm_one_sub {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5)
    (h5 : p.val ≠ 5) : ‖1-r‖ = 1 := by
  have h := root_good hr
  have hl := (good.one.add h.neg).small
  have hs := good.one.add ((good.one.add h).add
    (((good.one.add h).add (h.pow 2)).add (((good.one.add h).add (h.pow 2)).add (h.pow 3))))
  let T := 1+((1+r)+((1+r+r^2)+(1+r+r^2+r^3)))
  have ht : ‖T‖ ≤ 1 := hs.small
  have H : (1-r)*T=5 := by unfold T; linear_combination -fivesum hr
  have H' := congrArg Norm.norm H
  have hv : ‖(5:PadicAlgCl p.val)‖=1 := by simpa [VExact,rawCost,h5] using v5 p
  rw [norm_mul,hv] at H'
  rw [← sub_eq_add_neg] at hl
  exact le_antisymm hl (by nlinarith [norm_nonneg (1-r)])

lemma good_A (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5) :
    good p (A D r) := by
  have h := root_good hr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp D.he with he|he
  · rw [A,he,pow_zero,div_one,sub_eq_add_neg]
    exact (good.int _).add (((good.int _).mul h).neg)
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hd : (5:ℤ) ∣ D.x-D.y := by
      have hh := D.eq
      rw [he] at hh
      exact ramified_linear (p := 5) hh
    obtain ⟨m,hm⟩ := hd
    rw [A_poly D hr he hm]
    have g1 := good.one.add h
    have g2 := g1.add (h.pow 2)
    exact (good.int _).add ((good.int m).mul
      (((good.one.add g1).add g2).add (g2.add (h.pow 3))))


lemma D_jet (D : Data) (p : Nat.Primes) : JExact (D.z:PadicAlgCl p.val)
    (D.z.natAbs.factorization p.val) ((D.z.natAbs.factorization p.val:ℝ)-1) := by
  rw [Nat.factorization_def _ p.property]
  exact JExact.intCast (nzZ D)

lemma point_norm (D : Data) {r : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5)
    (h5 : p.val ≠ 5) : ‖A D r‖ = ‖(D.x : PadicAlgCl p.val)-D.y*r‖ := by
  rw [A, norm_div,norm_pow,norm_one_sub hr h5,one_pow,div_one]

lemma sep_norm {r s : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5)
    (hs : IsPrimitiveRoot s 5) (hne : s ≠ r) (h5 : p.val ≠ 5) : ‖s-r‖ = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hn := hs.ne_zero (by decide)
  have hc : IsPrimitiveRoot (r/s) 5 := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_prime_iff,div_pow,hr.pow_eq_one,hs.pow_eq_one]
    exact ⟨div_one _,fun h => hne ((div_eq_one_iff_eq hn).mp h).symm⟩
  rw [show s-r = s*(1-r/s) by rw [mul_sub,mul_one,mul_div_cancel₀ _ hn],
    norm_mul,norm_root hs,norm_one_sub hc h5, mul_one]

lemma isolated (D : Data) {r s : PadicAlgCl p.val} (hr : IsPrimitiveRoot r 5)
    (hs : IsPrimitiveRoot s 5) (hne : s ≠ r) (h5 : p.val ≠ 5)
    (ha : ‖A D r‖ < 1) : ‖A D s‖ = 1 := by
  by_contra hb
  have hb' := lt_of_le_of_ne (good_A D hs).small hb
  rw [point_norm D hr h5] at ha
  rw [point_norm D hs h5] at hb'
  have hy : ‖(D.y:PadicAlgCl p.val)‖ < 1 := by
    have H := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha ((norm_neg _).trans_lt hb'))
    rw [← sub_eq_add_neg] at H
    rw [show ((D.x : PadicAlgCl p.val)-D.y*r)-(D.x-D.y*s) = D.y*(s-r) by ring,
      norm_mul, sep_norm hr hs hne h5,mul_one] at H
    exact H
  have hx : ‖(D.x:PadicAlgCl p.val)‖ < 1 := by
    have h1 : ‖(D.y : PadicAlgCl p.val)*r‖ < 1 := by rwa [norm_mul,norm_root hr,mul_one]
    have H := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha h1)
    rwa [sub_add_cancel] at H
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_nat_coprime.mpr D.cop
  have hab' : (a : PadicAlgCl p.val)*D.x + b*D.y = 1 := by exact_mod_cast hab
  have h1 : ‖(a : PadicAlgCl p.val)*D.x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (good.int a).small).trans_lt hx
  have h2 : ‖(b : PadicAlgCl p.val)*D.y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (good.int b).small).trans_lt hy
  have H := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  rw [hab',norm_one] at H
  exact lt_irrefl _ H

end
end StrongFermat.Five
