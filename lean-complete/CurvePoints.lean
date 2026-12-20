module

public import Triples

@[expose] public section

open NumberField StrongFermat.SmallResidues
namespace StrongFermat
noncomputable section

variable {p g : ℕ} {K : Type*} [Field K] [NumberField K]

theorem seed_nonzero (S : Seed p K) (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : K} (hr : IsPrimitiveRoot r p) :
    U S.branch (S.x:K) S.y r ≠ 0 := by
  have H (x y : ℤ) (hne : x ≠ y) : (x:K)-y*r ≠ 0 := by
    intro he
    have hh := congrArg (· ^ p) (sub_eq_zero.mp he)
    rw [mul_pow, hr.pow_eq_one, mul_one] at hh
    exact hne ((hp.odd_of_ne_two (by omega)).pow_inj.mp (by exact_mod_cast hh))
  cases S.branch
  · exact div_ne_zero (H S.x S.y S.diff) (sub_ne_zero.mpr (hr.ne_one hp.one_lt).symm)
  · exact div_ne_zero (H S.x S.y S.diff) (root_not_neg hp hp5 hr)
  · exact H S.y S.x S.diff.symm

theorem seed_distinct (S : Seed p K) (hp : p.Prime) (hp5 : 5 ≤ p)
    {a c : K} (ha : IsPrimitiveRoot a p) (hc : IsPrimitiveRoot c p) (hne : a ≠ c) :
    U S.branch (S.x:K) S.y a ≠ U S.branch (S.x:K) S.y c := by
  have hn := sub_ne_zero.mpr hne
  cases S.branch <;> simp only [U] <;> intro H
  · rw [div_eq_div_iff (sub_ne_zero.mpr (ha.ne_one hp.one_lt).symm)
        (sub_ne_zero.mpr (hc.ne_one hp.one_lt).symm)] at H
    have hh : ((S.x:K)-S.y)*(a-c)=0 := by linear_combination H
    exact S.diff (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn))
  · rw [div_eq_div_iff (root_not_neg hp hp5 ha) (root_not_neg hp hp5 hc)] at H
    have hh : ((S.x:K)+S.y)*(a-c)=0 := by linear_combination H
    have he := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_right hn)
    exact S.opp (by exact_mod_cast he)
  · have hh : (S.x:K)*(a-c)=0 := by linear_combination -H
    exact S.xn (by exact_mod_cast (mul_eq_zero.mp hh).resolve_right hn)

/-- Two explicit points from one seed. The new point differs from the center
in its ordinate, independently of the choice of p-th root. -/
theorem curve_from_seed (S : Seed p K) (hp : p.Prime) (hpg : p = 2*g+1) (hp5 : 5 ≤ p)
    {r : K} (hr : IsPrimitiveRoot r p) (j : ℕ) (hj : j < (p-1)/2) :
    let T := ind S.branch j r
    let k := ratioK S.branch r
    let a := U S.branch (S.x:K) S.y T.1
    let b := U S.branch (S.x:K) S.y T.2.1
    let c := U S.branch (S.x:K) S.y T.2.2
    k ≠ 0 ∧ k ≠ 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧
    b-c = k*(a-c) ∧ OnCurve p g k (1/k) ((1+1/k)/(2*k^g)) ∧
    (a/c+b/c/k)/(2*k^g) ≠ (1+1/k)/(2*k^g) ∧
    ∃ d : K, d^p = (a/c)*(b/c) ∧ OnCurve p g k (d/k) ((a/c+b/c/k)/(2*k^g)) := by
  intro T k a b c
  obtain ⟨h₁,h₂,h₃,h₄⟩ := triple_indices hp hp5 S.branch hr j hj
  obtain ⟨hk,hk1⟩ := ratio_nonzero hp hp5 S.branch hr
  have hC : c ≠ 0 := seed_nonzero S hp hp5 h₃
  have hd : a ≠ c := seed_distinct S hp hp5 h₁ h₃ h₄
  have H : b-c = k*(a-c) := triple_relation hp hp5 S.branch _ _ hr j
  refine ⟨hk,hk1,seed_nonzero S hp hp5 h₁,seed_nonzero S hp hp5 h₂,hC,hd,H,
    center_point hpg hk,?_,ratio_point hpg hk hC H (S.powers _ h₁) (S.powers _ h₂) (S.powers _ h₃)⟩
  have hk' : k ≠ 0 := hk
  intro eq
  have hm := (div_left_inj' (show 2*k^g ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hk'))).mp eq
  field_simp at hm
  have ht : 2*k*(a-c) = 0 := by linear_combination hm-H
  exact mul_ne_zero (mul_ne_zero (by norm_num) hk') (sub_ne_zero.mpr hd) ht

end
end StrongFermat
#print axioms StrongFermat.curve_from_seed
