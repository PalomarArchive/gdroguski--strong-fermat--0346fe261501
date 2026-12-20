module

public import FiveTests

@[expose] public section
open NumberField
open scoped NumberField
namespace StrongFermat.Sieve.Fifth

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 61) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 151) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 251) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 271) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩

theorem plain_multiple (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
    (x y : ℤ)
    (hd : (5:ℤ)^2 ∣ y)
    (hw : ∀ s : 𝓞 K, IsPrimitiveRoot s 5 → ∃ w : 𝓞 K, (x:𝓞 K)-y*s=w^5) :
    5777997775 ∣ y.natAbs := by
  have h0 : 25 ∣ y.natAbs := Int.natCast_dvd.mp (by simpa using hd)
  have t11 : 11 ∣ y.natAbs := Int.natCast_dvd.mp
    (zero_dvd K (show Plain 5 11 3 from ⟨test11.1,test11.2.1,test11.2.2.1,test11.2.2.2.1⟩) x y hw)
  have h1 := (by decide +kernel : Nat.Coprime 25 11).mul_dvd_of_dvd_of_dvd h0 t11
  have t31 : 31 ∣ y.natAbs := Int.natCast_dvd.mp
    (zero_dvd K (show Plain 5 31 2 from ⟨test31.1,test31.2.1,test31.2.2.1,test31.2.2.2.1⟩) x y hw)
  have h2 := (by decide +kernel : Nat.Coprime 275 31).mul_dvd_of_dvd_of_dvd h1 t31
  have t41 : 41 ∣ y.natAbs := Int.natCast_dvd.mp
    (zero_dvd K (show Plain 5 41 10 from ⟨test41.1,test41.2.1,test41.2.2.1,test41.2.2.2.1⟩) x y hw)
  have h3 := (by decide +kernel : Nat.Coprime 8525 41).mul_dvd_of_dvd_of_dvd h2 t41
  have t61 : 61 ∣ y.natAbs := Int.natCast_dvd.mp
    (zero_dvd K (show Plain 5 61 9 from ⟨test61.1,test61.2.1,test61.2.2.1,test61.2.2.2.1⟩) x y hw)
  have h4 := (by decide +kernel : Nat.Coprime 349525 61).mul_dvd_of_dvd_of_dvd h3 t61
  have t271 : 271 ∣ y.natAbs := Int.natCast_dvd.mp
    (zero_dvd K test271 x y hw)
  have h5 := (by decide +kernel : Nat.Coprime 21321025 271).mul_dvd_of_dvd_of_dvd h4 t271
  exact h5

theorem shift_multiple (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
    (x y c : ℤ) (hc : c = 1 ∨ c = -1)
    (hd : (5:ℤ)^2 ∣ (x-c*y))
    (hw : ∀ s : 𝓞 K, IsPrimitiveRoot s 5 → ∃ w : 𝓞 K, (x:𝓞 K)-y*s=(c-s)*w^5) :
    82956280138658485993775 ∣ (x-c*y).natAbs := by
  have h0 : 25 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp (by simpa using hd)
  have t11 : 11 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) (show Shifts 5 11 3 from ⟨test11.1,test11.2.1,test11.2.2.1,test11.2.2.2.2⟩) x y c hc hw)
  have h1 := (by decide +kernel : Nat.Coprime 25 11).mul_dvd_of_dvd_of_dvd h0 t11
  have t31 : 31 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) (show Shifts 5 31 2 from ⟨test31.1,test31.2.1,test31.2.2.1,test31.2.2.2.2⟩) x y c hc hw)
  have h2 := (by decide +kernel : Nat.Coprime 275 31).mul_dvd_of_dvd_of_dvd h1 t31
  have t41 : 41 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) (show Shifts 5 41 10 from ⟨test41.1,test41.2.1,test41.2.2.1,test41.2.2.2.2⟩) x y c hc hw)
  have h3 := (by decide +kernel : Nat.Coprime 8525 41).mul_dvd_of_dvd_of_dvd h2 t41
  have t61 : 61 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) (show Shifts 5 61 9 from ⟨test61.1,test61.2.1,test61.2.2.1,test61.2.2.2.2⟩) x y c hc hw)
  have h4 := (by decide +kernel : Nat.Coprime 349525 61).mul_dvd_of_dvd_of_dvd h3 t61
  have t71 : 71 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test71 x y c hc hw)
  have h5 := (by decide +kernel : Nat.Coprime 21321025 71).mul_dvd_of_dvd_of_dvd h4 t71
  have t101 : 101 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test101 x y c hc hw)
  have h6 := (by decide +kernel : Nat.Coprime 1513792775 101).mul_dvd_of_dvd_of_dvd h5 t101
  have t151 : 151 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test151 x y c hc hw)
  have h7 := (by decide +kernel : Nat.Coprime 152893070275 151).mul_dvd_of_dvd_of_dvd h6 t151
  have t191 : 191 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test191 x y c hc hw)
  have h8 := (by decide +kernel : Nat.Coprime 23086853611525 191).mul_dvd_of_dvd_of_dvd h7 t191
  have t241 : 241 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test241 x y c hc hw)
  have h9 := (by decide +kernel : Nat.Coprime 4409589039801275 241).mul_dvd_of_dvd_of_dvd h8 t241
  have t251 : 251 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test251 x y c hc hw)
  have h10 := (by decide +kernel : Nat.Coprime 1062710958592107275 251).mul_dvd_of_dvd_of_dvd h9 t251
  have t311 : 311 ∣ (x-c*y).natAbs := Int.natCast_dvd.mp
    (shifted_dvd K (by decide) test311 x y c hc hw)
  have h11 := (by decide +kernel : Nat.Coprime 266740450606618926025 311).mul_dvd_of_dvd_of_dvd h10 t311
  exact h11

/-- Lower bounds apply to the same displacement at every selected prime. -/
theorem five_lower {x y z : ℤ} {e : ℕ} (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (cop : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range 5, x^i * y^(5-1-i)) = (5 : ℤ)^e * z^5) :
    (5777997775 ∣ x.natAbs ∨ 5777997775 ∣ y.natAbs) ∧ 5777997775 ≤ x.natAbs ∨
    (82956280138658485993775 ∣ (x-y).natAbs ∨ 82956280138658485993775 ∣ (x+y).natAbs) ∧ 41478140069329242996888 ≤ x.natAbs := by
  let K := CyclotomicField 5 ℚ
  let : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ
  rcases small_branches K (p := 5) (.inl rfl) hy cop h with
    ⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩
  · have H : 82956280138658485993775 ∣ (x-y).natAbs := by
      simpa using shift_multiple K x y 1 (.inl rfl) (by simpa using hd) (by simpa using hw)
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr (show x-y ≠ 0 by omega)) H
    have := Int.natAbs_sub_le x y
    exact .inr ⟨.inl H, by omega⟩
  · have H := plain_multiple K x y hd hw
    exact .inl ⟨.inr H,(Nat.le_of_dvd (Int.natAbs_pos.mpr hy) H).trans hlt.le⟩
  · have H := plain_multiple K y x hd (swap K x y hw)
    exact .inl ⟨.inl H,Nat.le_of_dvd (by omega) H⟩
  · have H : 82956280138658485993775 ∣ (x+y).natAbs := by
      simpa using shift_multiple K x y (-1) (.inr rfl) (by simpa using hd) (by simpa using hw)
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr (show x+y ≠ 0 by omega)) H
    have := Int.natAbs_add_le x y
    exact .inr ⟨.inr H,by omega⟩

end StrongFermat.Sieve.Fifth
#print axioms StrongFermat.Sieve.Fifth.five_lower
