module

public import FifthProof
public import BoundedFive

@[expose] public section
open NumberField
open scoped NumberField
namespace StrongFermat
open Certificate
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma shift_cop {x y : ℤ} (h : x.natAbs.Coprime y.natAbs) (c : ℤ) :
    y.natAbs.Coprime (x-c*y).natAbs := by
  apply Nat.coprime_of_dvd'
  intro p _ hy hd
  have hx : (p:ℤ) ∣ x :=
    (dvd_sub_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hy) c)).mp (Int.natCast_dvd.mpr hd)
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd (Int.natCast_dvd.mp hx) hy

/-- Only three closed Boolean tests remain. This theorem uses no native computation. -/
theorem residual_of_certificates {P R U : Evidence}
    (hP : P.valid 0 (2^123) = true) (hR : R.valid 1 (2^124) = true)
    (hU : U.valid (-1) (2^124) = true) : ResidualFive := by
  intro D hbig
  obtain ⟨x,y,z,e,_,hy,hlt,cop,h⟩ := D
  change x.natAbs < 2^123 at hbig
  let K := CyclotomicField 5 ℚ
  let : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ
  rcases small_branches K (p := 5) (.inl rfl) hy cop h with
    ⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩
  · have hc : Certificate.Chart 1 y (x-y) := by
      apply Certificate.chart K
      intro s hs
      obtain ⟨w,hw'⟩ := hw s hs
      refine ⟨w,?_⟩
      simp only [one_ne_zero,ite_false,Int.cast_one,Int.cast_sub]
      linear_combination hw'
    have hcp : y.natAbs.Coprime (x-y).natAbs := by simpa using shift_cop cop 1
    have := Int.natAbs_sub_le x y
    exact R.excludes hR hc (by simpa using hd) (by omega) hcp (by omega) (by omega)
  · have hc : Certificate.Chart 0 x y := by
      apply Certificate.chart K
      simpa using hw
    exact P.excludes hP hc (by simpa using hd) hy cop (by omega) (by omega)
  · have hc : Certificate.Chart 0 y x := by
      apply Certificate.chart K
      simpa using Sieve.swap K x y hw
    exact P.excludes hP hc (by simpa using hd) (by omega) cop.symm (by omega) (by omega)
  · have hc : Certificate.Chart (-1) y (x+y) := by
      apply Certificate.chart K
      intro s hs
      obtain ⟨w,hw'⟩ := hw s hs
      refine ⟨w,?_⟩
      simp only [neg_ne_zero.mpr one_ne_zero,ite_false,Int.cast_neg,Int.cast_one,Int.cast_add]
      linear_combination hw'
    have hcp : y.natAbs.Coprime (x+y).natAbs := by simpa using shift_cop cop (-1)
    have := Int.natAbs_add_le x y
    exact U.excludes hU hc (by simpa using hd) (by omega) hcp (by omega) (by omega)
end StrongFermat
#print axioms StrongFermat.residual_of_certificates
