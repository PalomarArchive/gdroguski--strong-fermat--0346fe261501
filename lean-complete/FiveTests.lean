module

public import ModBranches

@[expose] public section
namespace StrongFermat.Sieve.Fifth
variable {q : ℕ} [Fact q.Prime]

def sweep (f : ℕ → Bool) : ℕ → Bool
| 0 => true
| n+1 => f n && sweep f n

theorem point {f : ℕ → Bool} {n i : ℕ} (h : sweep f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    · exact ih h.2 hlt


def diff (x y : ℕ) : Bool :=
  x != 0 && y != 0 && x != y

def cross (q a b c d t : ℕ) : Bool :=
  let v (k : ℕ) := (t+k)^((q-1)/5)%q
  diff (v a) (v b) || diff (v a) (v c) || diff (v a) (v d) ||
    diff (v b) (v c) || diff (v b) (v d) || diff (v c) (v d)

theorem to_forbid {g : ZMod q → ZMod q} {r : ZMod q}
    (h : sweep (cross q (g r).val (g (r^2)).val (g (r^3)).val (g (r^4)).val) q = true) :
    forbid 5 q g r := by
  intro t
  have H := point h t.isLt
  have chk (i j : ℕ) (hi : 0 < i) (hi' : i < 5) (hj : 0 < j) (hj' : j < 5)
      (hf : diff ((t.val+(g (r^i)).val)^((q-1)/5)%q)
          ((t.val+(g (r^j)).val)^((q-1)/5)%q) = true) :
      ∃ u v : Fin 5, 0 < u.val ∧ 0 < v.val ∧
        clash 5 q t.val (g (r^u.val)) (g (r^v.val)) = true := by
    refine ⟨⟨i,hi'⟩,⟨j,hj'⟩,hi,hj,?_⟩
    have reduce (z : ZMod q) : (t.val+z.val)^((q-1)/5)%q =
        ((t.val+z)^((q-1)/5)).val := by
      rw [← ZMod.val_natCast,Nat.cast_pow,Nat.cast_add,ZMod.natCast_zmod_val]
    simp only [diff, Bool.and_eq_true, bne_iff_ne, reduce] at hf
    simp only [clash, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨fun h => hf.1.1 (by rw [h,ZMod.val_zero]), fun h => hf.1.2
      (by rw [h,ZMod.val_zero])⟩, fun h => hf.2 (congrArg ZMod.val h)⟩
  simp only [cross,Bool.or_eq_true] at H
  rcases H with ((((h|h)|h)|h)|h)|h
  · exact chk 1 2 (by decide) (by decide) (by decide) (by decide) (by simpa only [pow_one] using h)
  · exact chk 1 3 (by decide) (by decide) (by decide) (by decide) (by simpa only [pow_one] using h)
  · exact chk 1 4 (by decide) (by decide) (by decide) (by decide) (by simpa only [pow_one] using h)
  · exact chk 2 3 (by decide) (by decide) (by decide) (by decide) h
  · exact chk 2 4 (by decide) (by decide) (by decide) (by decide) h
  · exact chk 3 4 (by decide) (by decide) (by decide) (by decide) h
end StrongFermat.Sieve.Fifth
namespace StrongFermat.Sieve.Fifth
open NumberField
open scoped NumberField
noncomputable section

def Plain (p q : ℕ) [Fact q.Prime] (r : ZMod q) : Prop :=
  r ^ p = 1 ∧ r ≠ 1 ∧ p ∣ q-1 ∧
  forbid p q (fun a => -a) r

def Shifts (p q : ℕ) [Fact q.Prime] (r : ZMod q) : Prop :=
  r ^ p = 1 ∧ r ≠ 1 ∧ p ∣ q-1 ∧
  forbid p q (fun a => (1-a)⁻¹) r ∧
  forbid p q (fun a => (-1-a)⁻¹) r


variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- At the zero chart Y is the displacement. -/
theorem zero_dvd (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {r : ZMod q} (tst : Plain p q r) (x y : ℤ)
    (hu : ∀ s : 𝓞 K, IsPrimitiveRoot s p → ∃ w : 𝓞 K, (x:𝓞 K)-y*s=w^p) : (q:ℤ) ∣ y := by
  obtain ⟨hr,hn,hd,hf⟩ := tst
  have hp := IsCyclotomicExtension.zeta_spec p ℚ K
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hnz
  apply excluded (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hr hn)) hd hf
    (t := (x : ZMod q)/y) hnz
  intro s hs
  obtain ⟨f,hf⟩ := specialize hp hs
  obtain ⟨w, hw⟩ := hu hp.toInteger hp.toInteger_isPrimitiveRoot
  have H := congrArg f hw
  rw [map_sub,map_mul,map_intCast,map_intCast,hf,map_pow] at H
  exact ⟨f w,by rw [add_mul,div_mul_cancel₀ _ hnz,neg_mul,mul_comm s,← sub_eq_add_neg,H]⟩

/-- At the other two charts the displacement is X-cY for c=±1. -/
theorem shifted_dvd (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp5 : 5 ≤ p) {r : ZMod q} (tst : Shifts p q r) (x y c : ℤ)
    (hc : c = 1 ∨ c = -1)
    (hu : ∀ s : 𝓞 K, IsPrimitiveRoot s p →
      ∃ w : 𝓞 K, (x:𝓞 K)-y*s=(c-s)*w^p) : (q:ℤ) ∣ x-c*y := by
  obtain ⟨hr,hn,hd,hpos,hneg⟩ := tst
  have hp := IsCyclotomicExtension.zeta_spec p ℚ K
  have hpr : p.Prime := Fact.out
  have hc' : forbid p q (fun a => ((c:ZMod q)-a)⁻¹) r := by
    rcases hc with rfl|rfl
    · simpa using hpos
    · simpa using hneg
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul]
  by_contra hnz
  apply excluded (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hr hn)) hd hc'
    (t := (y:ZMod q)/(x-c*y)) hnz
  intro s hs
  obtain ⟨f,hf⟩ := specialize hp hs
  obtain ⟨w, hw⟩ := hu hp.toInteger hp.toInteger_isPrimitiveRoot
  have H := congrArg f hw
  simp only [map_sub,map_mul,map_intCast,hf,map_pow] at H
  have hden : (c:ZMod q)-s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have H2 : s^2=1 := by rw [← heq]; rcases hc with rfl|rfl <;> norm_num
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((hs.pow_eq_one_iff_dvd 2).mp H2)
  refine ⟨f w,?_⟩
  rw [add_mul,div_mul_cancel₀ _ hnz]
  field_simp
  linear_combination H

end
end StrongFermat.Sieve.Fifth

namespace StrongFermat.Sieve.Fifth
local instance : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test11 : Tests 5 11 3 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test31 : Tests 5 31 2 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test41 : Tests 5 41 10 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 61) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test61 : Tests 5 61 9 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test71 : Shifts 5 71 5 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test101 : Shifts 5 101 36 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 151) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test151 : Shifts 5 151 8 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test191 : Shifts 5 191 39 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test241 : Shifts 5 241 87 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 251) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test251 : Shifts 5 251 20 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel

local instance : Fact (Nat.Prime 271) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test271 : Plain 5 271 10 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_⟩
  decide +kernel

local instance : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem test311 : Shifts 5 311 6 := by
  refine ⟨by decide +kernel,by decide,by decide,to_forbid ?_,to_forbid ?_⟩ <;> decide +kernel
end StrongFermat.Sieve.Fifth
