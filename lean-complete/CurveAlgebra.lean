module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace StrongFermat
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def delta (g : ℕ) (k : K) := (1-1/k)/(2*k^g)

/-- Affine equation of the common curve in §5. -/
def OnCurve (p g : ℕ) (k x y : K) : Prop := y^2 = x^p + (delta g k)^2

/-- The arithmetic construction gives an actual point for every choice
of the p-th root, which also allows the near-one choice at p. -/
theorem point_identity {p g : ℕ} (hpg : p = 2*g+1)
    {k u w a : K} (hk : k ≠ 0) (hw : w-1=k*(u-1)) (ha : a^p=u*w) :
    OnCurve p g k (a/k) ((u+w/k)/(2*k^g)) := by
  have hd : u-w/k = 1-1/k := by field_simp; linear_combination -hw
  unfold OnCurve delta
  rw [div_pow a, ha, ← hd, show k^p = (k^g)^2*k by rw [hpg,pow_succ,mul_comm 2 g,pow_mul]]
  field_simp
  ring

theorem center_point {p g : ℕ} (hpg : p = 2*g+1) {k : K} (hk : k ≠ 0) :
    OnCurve p g k (1/k) ((1+1/k)/(2*k^g)) :=
  point_identity hpg hk (by ring) (by simp)

theorem ratio_point {p g : ℕ} (hpg : p = 2*g+1)
    {k A B C : K} (hk : k ≠ 0) (hC : C ≠ 0) (h : B-C=k*(A-C))
    (ha : ∃ a : K, a^p=A) (hb : ∃ b : K, b^p=B) (hc : ∃ c : K, c^p=C) :
    ∃ a : K, a^p=(A/C)*(B/C) ∧
      OnCurve p g k (a/k) ((A/C+B/C/k)/(2*k^g)) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  have hroot : ((a/c)*(b/c))^p = a^p/c^p*(b^p/c^p) := by rw [mul_pow,div_pow,div_pow]
  refine ⟨_,hroot,point_identity hpg hk ?_ hroot⟩
  rw [div_sub_one hC,div_sub_one hC,h,mul_div_assoc]

end
end StrongFermat
#print axioms StrongFermat.ratio_point
