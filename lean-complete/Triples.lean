module

public import Seed
public import CurveAlgebra

@[expose] public section

open NumberField StrongFermat.SmallResidues
namespace StrongFermat
noncomputable section

variable {p g : ℕ} {K : Type*} [Field K] [NumberField K]

/-- §7 uses one ratio parameter for the first two branches and another
for the translated triples in the zero branch. -/
def ratioK (b : Branch) (r : K) : K :=
  match b with
  | .zero => r/(1+r)
  | _ => r/(1+r+r^2)

def ind (b : Branch) (j : ℕ) (r : K) : K × K × K :=
  match b with
  | .zero => (r^(1+j),r^(2+j),r^(3+j))
  | .ram => (r,r^2,r^4)
  | .unit => (r,r⁻¹,(r⁻¹)^2)

omit [NumberField K] in
theorem triple_indices (hp : p.Prime) (hp5 : 5 ≤ p) (b : Branch)
    {r : K} (hr : IsPrimitiveRoot r p) (j : ℕ) (hj : j < (p-1)/2) :
    let T := ind b j r
    IsPrimitiveRoot T.1 p ∧ IsPrimitiveRoot T.2.1 p ∧ IsPrimitiveRoot T.2.2 p ∧
      T.1 ≠ T.2.2 := by
  have hc (i : ℕ) (hi : 0 < i) (hlt : i < p) : Nat.Coprime i p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hlt)).symm
  have h4 : 4 < p := by omega
  have hn := hr.ne_zero hp.ne_zero
  have h1 : r ^ 1 ≠ r^4 := fun h => (by decide : (1:ℕ) ≠ 4) (hr.pow_inj (by omega) h4 h)
  cases b
  · exact ⟨hr, hr.pow_of_coprime 2 (hc _ (by decide) (by omega)),
        hr.pow_of_coprime 4 (hc _ (by decide) h4),by simpa [ind] using h1⟩
  · refine ⟨hr,hr.inv,hr.inv.pow_of_coprime 2 (hc _ (by decide) (by omega)),?_⟩
    change r ≠ (r⁻¹)^2
    intro he
    have H : r^3=1 := by rw [pow_succ,show r^2*r=r^2*(r⁻¹)^2 from congrArg (r^2 * ·) he]; field_simp
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((hr.pow_eq_one_iff_dvd 3).mp H)
  · refine ⟨hr.pow_of_coprime _ (hc (1+j) (by omega) (by omega)),
        hr.pow_of_coprime _ (hc (2+j) (by omega) (by omega)),
        hr.pow_of_coprime _ (hc (3+j) (by omega) (by omega)),?_⟩
    exact fun h => (show 1+j ≠ 3+j by omega) (hr.pow_inj (by omega) (by omega) h)

omit [NumberField K] in
theorem ratio_nonzero (hp : p.Prime) (hp5 : 5 ≤ p) (b : Branch)
    {r : K} (hr : IsPrimitiveRoot r p) : ratioK b r ≠ 0 ∧ ratioK b r ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := cyclo_units hr hp5
  have hsq := hr.pow_of_coprime 2
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm)
  have h4 := (cyclo_units hsq hp5).1.ne_zero
  have hn := hr.ne_zero hp.ne_zero
  have h := h3.ne_zero
  have hx : r/(1+r+r^2) ≠ 1 := by
    intro he
    apply h4
    linear_combination -(div_eq_one_iff_eq h).mp he
  cases b
  · exact ⟨div_ne_zero hn h,hx⟩
  · exact ⟨div_ne_zero hn h,hx⟩
  · refine ⟨div_ne_zero hn h2.ne_zero,?_⟩
    change r/(1+r) ≠ 1
    rw [ne_eq,div_eq_one_iff_eq h2.ne_zero]
    simp

theorem triple_relation (hp : p.Prime) (hp5 : 5 ≤ p) (b : Branch) (x y : K)
    {r : K} (hr : IsPrimitiveRoot r p) (j : ℕ) :
    let T := ind b j r
    U b x y T.2.1 - U b x y T.2.2 = ratioK b r * (U b x y T.1 - U b x y T.2.2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hr2 := hr.pow_of_coprime 2
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm)
  have hr4 := hr.pow_of_coprime 4
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm)
  have h1 := sub_ne_zero.mpr (hr.ne_one hp.one_lt).symm
  have h2 := sub_ne_zero.mpr (hr2.ne_one hp.one_lt).symm
  have h4 := sub_ne_zero.mpr (hr4.ne_one hp.one_lt).symm
  obtain ⟨h₂,h₃⟩ := cyclo_units hr hp5
  have h₂' := h₂.ne_zero
  have h₃' := h₃.ne_zero
  have hn := hr.ne_zero hp.ne_zero
  have hu := root_not_neg hp hp5 hr
  have hu' := root_not_neg hp hp5 hr.inv
  have hu'' := root_not_neg hp hp5 hr2
  have hu''' : -1-(r⁻¹)^2 ≠ 0 := by rw [inv_pow]; exact root_not_neg hp hp5 hr2.inv
  cases b <;> simp only [U,ind,ratioK]
  · field_simp
    ring
  · have e (z : K) (hnz : z ≠ 0) (h1 : -1-z ≠ 0) (h2 : -1-z⁻¹ ≠ 0) :
        (x-y*z⁻¹)/(-1-z⁻¹) = (z*x-y)/(-1-z) := by
      rw [div_eq_div_iff h2 h1]
      field_simp
      ring
    rw [inv_pow,e r hn hu hu',e (r^2) (pow_ne_zero _ hn) hu'' (root_not_neg hp hp5 hr2.inv)]
    rw [show -1-r = -(1+r) by ring, show -1-r^2 = -(1+r^2) by ring]
    have hn2 := (cyclo_units hr2 hp5).1.ne_zero
    field_simp
    ring
  · simp only [pow_add]
    field_simp
    ring

end
end StrongFermat
