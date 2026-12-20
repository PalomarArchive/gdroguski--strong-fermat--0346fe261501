module

public import CurvePoints
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

open NumberField StrongFermat.SmallResidues
open scoped NumberField

namespace StrongFermat
noncomputable section

variable {K : Type*} [Field K]
variable {p g : ℕ}

def globalUnit (x : K) : Prop :=
  ∃ a : 𝓞 K, IsUnit a ∧ (a:K) = x

theorem globalUnit.mul {x y : K} (hx : globalUnit x) (hy : globalUnit y) :
    globalUnit (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a*b,ha.mul hb,rfl⟩

theorem globalUnit.pow {x : K} (hx : globalUnit x) (n : ℕ) :
    globalUnit (x^n) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a^n,ha.pow _,by simp⟩

theorem globalUnit.inv {x : K} (hx : globalUnit x) :
    globalUnit x⁻¹ := by
  obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hx
  refine ⟨↑a⁻¹,(a⁻¹).isUnit,?_⟩
  have he : (((a⁻¹ : (𝓞 K)ˣ):𝓞 K):K) * ((a:𝓞 K):K) = 1 := by
    exact congrArg (algebraMap (𝓞 K) K) (Units.inv_mul a)
  exact eq_inv_of_mul_eq_one_left he

theorem globalUnit.div {x y : K} (hx : globalUnit x) (hy : globalUnit y) :
    globalUnit (x/y) := by rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem ratio_units [hp : Fact p.Prime] (hp5 : 5 ≤ p) {r : K} (hr : IsPrimitiveRoot r p)
    (b : Branch) : globalUnit (ratioK b r) ∧ globalUnit (ratioK b r - 1) := by
  have hr' := hr.toInteger_isPrimitiveRoot
  have hr2 := hr'.pow_of_coprime 2 ((hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm)
  obtain ⟨hu,hv⟩ := cyclo_units hr' hp5
  have hn := (cyclo_units hr2 hp5).1
  have U : globalUnit r := ⟨_,hr'.isUnit hp.out.ne_zero,rfl⟩
  have V : globalUnit (1+r) := ⟨_,hu, by simp [show algebraMap (𝓞 K) K hr.toInteger = r from rfl]⟩
  have W : globalUnit (1+r+r^2) := ⟨_,hv, by simp [show algebraMap (𝓞 K) K hr.toInteger = r from rfl]⟩
  have Z : globalUnit (-(1+r^2)) := ⟨_,hn.neg, by simp [show algebraMap (𝓞 K) K hr.toInteger = r from rfl]⟩
  have h2 := (cyclo_units hr hp5).1.ne_zero
  have h3 := (cyclo_units hr hp5).2.ne_zero
  have eq : r/(1+r+r^2)-1 = -(1+r^2)/(1+r+r^2) := by field_simp; ring
  cases b <;> simp only [ratioK]
  · rw [eq]; exact ⟨U.div W,Z.div W⟩
  · rw [eq]; exact ⟨U.div W,Z.div W⟩
  · rw [show r/(1+r)-1 = -1/(1+r) by field_simp; ring]
    exact ⟨U.div V,globalUnit.div (x := (-1:K)) ⟨-1,isUnit_one.neg,by simp⟩ V⟩

variable [NumberField K]

/-- Crucially 2δ is a unit at every finite place, including the dyadic ones. -/
theorem twice_delta_unit [hp : Fact p.Prime] (hp5 : 5 ≤ p) {r : K}
    (hr : IsPrimitiveRoot r p) (b : Branch) (g : ℕ) :
    globalUnit (2*delta g (ratioK b r)) := by
  obtain ⟨u,v⟩ := ratio_units hp5 hr b
  have hk := (ratio_nonzero hp.out hp5 b hr).1
  have he : 2*delta g (ratioK b r) = (ratioK b r-1)/(ratioK b r)^(g+1) := by
    unfold delta
    rw [pow_succ]
    field_simp
  rw [he]
  exact v.div (u.pow _)

/-- §5 valuation argument over any extension field. The multiplicative
valuation of the evaluation y-δ is a p-th power in the value group. -/
theorem evaluation_power {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {x y d : L} (hpg : p = 2*g+1)
    (he : y^2=x^p+d^2) (hx : x ≠ 0) (hd : v (2*d)=1) :
    ∃ z : Γ, v (y-d) = z^p := by
  have H : v (y+d)*v (y-d) = v x ^ p := by
    rw [← map_mul,← map_pow]
    congr 1
    linear_combination he
  rw [show 2*d = (y+d)-(y-d) by ring] at hd
  rcases lt_trichotomy (v (y+d)) (v (y-d)) with hl|heq|hl
  · rw [v.map_sub_eq_of_lt_right hl] at hd
    exact ⟨1,by rw [hd,one_pow]⟩
  · rw [heq, ← pow_two] at H
    have hn : v x ≠ 0 := (map_ne_zero v).mpr hx
    refine ⟨v (y-d)/(v x)^g,?_⟩
    rw [div_pow,pow_right_comm (v x) g p, ← H,
      show v (y-d)^p = (v (y-d)^2)^g*v (y-d) by rw [← pow_mul,← pow_succ,← hpg]]
    have hz : v (y-d) ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide : 2 ≠ 0)] at H
      exact pow_ne_zero p hn H.symm
    rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ hz))]
  · rw [v.map_sub_eq_of_lt_left hl] at hd
    rw [hd,one_mul] at H
    exact ⟨v x,H⟩

end
end StrongFermat
#print axioms StrongFermat.twice_delta_unit
#print axioms StrongFermat.evaluation_power
