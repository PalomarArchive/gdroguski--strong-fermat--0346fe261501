module

public import Centers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
open NumberField Finset
open scoped NumberField

namespace StrongFermat
noncomputable section

/-- Integer representing the sum of the n-th powers of ζ^a-1.
The a=0 term is zero for n>0. -/
def rotSum (p n : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), (if p ∣ i then (p:ℤ) else 0) * (-1)^(n-i) * n.choose i

variable {p n : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

omit [Fact p.Prime] in
theorem rotation_expansion {R : Type*} [CommRing R] [IsDomain R]
    {r : R} (hr : IsPrimitiveRoot r p) (n : ℕ) :
    (rotSum p n : R) = ∑ a ∈ range p, (r^a-1)^n := by
  classical
  have H (i : ℕ) : (∑ a ∈ range p, (r^a)^i) = if p ∣ i then (p:R) else 0 := by
    simp_rw [pow_right_comm r _ i]
    split
    · rename_i h
      rw [(hr.pow_eq_one_iff_dvd i).mpr h]
      simp
    · rename_i h
      have hn := mt (hr.pow_eq_one_iff_dvd i).mp h
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
      rw [geom_sum_mul, pow_right_comm, hr.pow_eq_one, one_pow,sub_self]
  simp_rw [sub_eq_add_neg,add_pow]
  rw [Finset.sum_comm]
  unfold rotSum
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← sum_mul,H]
  simp

omit [Fact p.Prime] in
theorem rotSum_low (hn : n < p) : rotSum p n = p * (-1:ℤ)^n := by
  unfold rotSum
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro i hi hne
  have := mem_range.mp hi
  simp [Nat.not_dvd_of_pos_of_lt (by omega : 0 < i) (by omega : i < p)]

theorem rotSum_boundary (h2 : p ≠ 2) : rotSum p p = 0 := by
  have hp : p.Prime := Fact.out
  unfold rotSum
  rw [sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp [ (hp.odd_of_ne_two h2).neg_one_pow]
  intro i hi hne
  have := mem_range.mp hi
  simp [Nat.not_dvd_of_pos_of_lt (by omega : 0 < i) (by omega : i < p)]

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
theorem rotSum_dvd {ζ : K} (hr : IsPrimitiveRoot ζ p) (n : ℕ) :
    (hr.toInteger-1)^n ∣ (rotSum p n : 𝓞 K) := by
  rw [rotation_expansion hr.toInteger_isPrimitiveRoot]
  exact Finset.dvd_sum fun a _ => pow_dvd_pow_of_dvd
    (by simpa using sub_dvd_pow_sub_pow hr.toInteger 1 a) _

theorem depth_to_int {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : 5 ≤ p)
    (k : ℕ) {a : ℤ} (h : (hr.toInteger-1)^((p-1)*k+1) ∣ (a:𝓞 K)) :
    (p:ℤ)^(k+1) ∣ a := by
  have prime : p.Prime := Fact.out
  induction k generalizing a with
  | zero =>
    simp only [mul_zero, zero_add,pow_one] at h ⊢
    exact (int_test hr (by omega)).mp h
  | succ k ih =>
    obtain ⟨b,hb⟩ := (int_test hr (by omega)).mp ((dvd_pow_self _ (by omega)).trans h)
    have ram := (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hr).symm.dvd
    rw [hb,Int.cast_mul,Int.cast_natCast, show (p-1)*(k+1)+1 = p-1+((p-1)*k+1) by ring, pow_add] at h
    have hh := (mul_dvd_mul ram (dvd_refl _)).trans h
    have hx := (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr prime.ne_zero)).mp hh
    rw [hb,pow_succ']
    exact mul_dvd_mul dvd_rfl (ih hx)

omit [Fact p.Prime] in
theorem index_precision (hp : 5 ≤ p) (hn : p < n) :
    (p-1)*(padicValNat p n + 1)+1 ≤ n := by
  have hv : p^(padicValNat p n) ∣ n := pow_padicValNat_dvd
  generalize padicValNat p n = a at *
  match a with
  | 0 => simp; omega
  | 1 =>
    rw [pow_one] at hv
    have h := Nat.le_of_dvd (show 0 < n-p by omega) (Nat.dvd_sub hv dvd_rfl)
    omega
  | a+2 =>
    have H : (p-1)*(a+2+1)+1 ≤ p^(a+2) := by
      clear hv
      induction a with
      | zero =>
        rw [pow_two]
        have := Nat.mul_le_mul_left p (show 3 ≤ p by omega)
        omega
      | succ a ih =>
        rw [show (a+1)+2=(a+2)+1 by omega, pow_succ]
        have hmul := Nat.mul_le_mul_left (p^(a+2)) (show 2 ≤ p by omega)
        have hlow := Nat.mul_le_mul_left (p-1) (show 1 ≤ a+2+1 by omega)
        rw [Nat.mul_add (p-1) (a+2+1) 1]
        omega
    exact H.trans (Nat.le_of_dvd (by omega) hv)

theorem rotSum_tail (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp : 5 ≤ p) (hn : p < n) : (p:ℤ)^(padicValNat p n + 2) ∣ rotSum p n := by
  have hr := IsCyclotomicExtension.zeta_spec p ℚ K
  exact depth_to_int hr hp _ ((pow_dvd_pow _ (index_precision hp hn)).trans (rotSum_dvd hr n))

theorem variation_precision {M n : ℕ} (hm : 3 ≤ M) (hn : 3 ≤ n) :
    3*M-2 + (p-1)*padicValNat p n.factorial ≤ n*M := by
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : n ≠ 0)
  have H : 3*M-2+ (n-1) ≤ n*M := by
    have hmul := Nat.mul_le_mul_right (n-3) (show 1 ≤ M by omega)
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm M n, mul_comm M 3] at hmul
    have := Nat.mul_le_mul_right M hn
    omega
  exact le_trans (Nat.add_le_add_left (show (p - 1) * padicValNat p n.factorial ≤ n - 1 by omega) _) H

end
end StrongFermat
#print axioms StrongFermat.rotSum_tail
#print axioms StrongFermat.variation_precision
