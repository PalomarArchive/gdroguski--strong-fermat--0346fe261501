module

public import ModBranches

@[expose] public section
open NumberField
open scoped NumberField
namespace StrongFermat.Sieve

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem test29 : Tests 7 29 16 := by
  unfold Tests forbid
  decide +kernel

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem test43 : Tests 7 43 41 := by
  unfold Tests forbid
  decide +kernel

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem test71 : Tests 7 71 45 := by
  unfold Tests forbid
  decide +kernel

theorem scale_lower {d : ℤ} (hne : d ≠ 0) (h7 : (7:ℤ)^2 ∣ d)
    (h29 : (29:ℤ) ∣ d) (h43 : (43:ℤ) ∣ d) (h71 : (71:ℤ) ∣ d) :
    4338313 ≤ d.natAbs := by
  have ha : 49 ∣ d.natAbs := Int.natCast_dvd.mp (by simpa using h7)
  have hb : (29:ℕ) ∣ d.natAbs := Int.natCast_dvd.mp h29
  have hc : (43:ℕ) ∣ d.natAbs := Int.natCast_dvd.mp h43
  have hd : (71:ℕ) ∣ d.natAbs := Int.natCast_dvd.mp h71
  have he := (by decide : Nat.Coprime 49 29).mul_dvd_of_dvd_of_dvd ha hb
  have hf := (by decide : Nat.Coprime 43 71).mul_dvd_of_dvd_of_dvd hc hd
  have hdiv := (by decide : Nat.Coprime (49*29) (43*71)).mul_dvd_of_dvd_of_dvd he hf
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv

theorem seven_lower {x y z : ℤ} {e : ℕ} (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (cop : x.natAbs.Coprime y.natAbs)
    (h : x^7-y^7 = (x-y)*(7:ℤ)^e*z^7) : 2^20 ≤ x.natAbs := by
  let K := CyclotomicField 7 ℚ
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  have hg : (∑ i ∈ Finset.range 7, x^i * y^(7-1-i)) = (7 : ℤ)^e * z^7 := by
    apply mul_right_cancel₀ (show x-y ≠ 0 by omega)
    rw [geom_sum₂_mul,h]; ring
  rcases small_branches K (p := 7) (.inr rfl) hy cop hg with
    ⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩
  · have H (q : ℕ) [Fact q.Prime] (r : ZMod q) (ht : Tests 7 q r) : (q:ℤ) ∣ x-y := by
      simpa using shifted_dvd K (by decide) ht x y 1 (.inl rfl) (by simpa using hw)
    have h1 := scale_lower (by omega) hd (H 29 _ test29) (H 43 _ test43) (H 71 _ test71)
    have := Int.natAbs_sub_le x y
    omega
  · have h1 := scale_lower hy hd (zero_dvd K test29 x y hw) (zero_dvd K test43 x y hw)
      (zero_dvd K test71 x y hw)
    omega
  · have h1 := scale_lower (by omega) hd (zero_dvd K test29 y x (swap K x y hw))
      (zero_dvd K test43 y x (swap K x y hw)) (zero_dvd K test71 y x (swap K x y hw))
    omega
  · have H (q : ℕ) [Fact q.Prime] (r : ZMod q) (ht : Tests 7 q r) : (q:ℤ) ∣ x+y := by
      simpa using shifted_dvd K (by decide) ht x y (-1) (.inr rfl) (by simpa using hw)
    have h1 := scale_lower (by omega) hd (H 29 _ test29) (H 43 _ test43) (H 71 _ test71)
    have := Int.natAbs_add_le x y
    omega

end StrongFermat.Sieve
#print axioms StrongFermat.Sieve.seven_lower
