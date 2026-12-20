module

public import Centers

@[expose] public section
open NumberField
open scoped NumberField

namespace StrongFermat
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

/-- At inertia degree one we can fit the first two digits of a local unit
by an integer times a root of unity. -/
theorem match_two {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : 5 ≤ p)
    {w : 𝓞 K} (hw : ¬hr.toInteger-1 ∣ w) :
    ∃ (a : ℤ) (i : ℕ), (hr.toInteger-1)^2 ∣ w-a*hr.toInteger^i := by
  let r := hr.toInteger
  let t := r-1
  have prime : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := near_int hr w
  have han : ¬(p:ℤ) ∣ a := by
    intro h
    exact hw ((dvd_sub_left ((int_test hr (by omega)).mpr h)).mp ha)
  obtain ⟨m,n,hm⟩ := ((Nat.prime_iff_prime_int.mp prime).coprime_iff_not_dvd.mpr han).symm
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,hc⟩ := near_int hr b
  let i := ((m*c) % (p:ℤ)).toNat
  have hi : (p:ℤ) ∣ m*c-i := by
    have H : (i:ℤ) = m*c % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [H]
    exact ⟨(m*c)/(p:ℤ),by linarith [Int.emod_add_mul_ediv (m*c) p]⟩
  have hd : (p:ℤ) ∣ c-a*i := by
    convert dvd_add (hi.mul_left a) (dvd_mul_right (p:ℤ) (c*n)) using 1
    linear_combination -c*hm
  have he : t ∣ b-(a:𝓞 K)*i := by
    have H : t ∣ (c:𝓞 K)-a*i := by simpa using (int_test hr (by omega)).mpr hd
    simpa using dvd_add hc H
  have hx : t^2 ∣ r^i-t*i-1 := by
    simpa [t] using sq_dvd_add_pow_sub_sub t 1 i
  refine ⟨a,i,?_⟩
  have hv : t^2 ∣ t*(b-(a:𝓞 K)*i) := by
    rw [pow_two]
    exact mul_dvd_mul dvd_rfl he
  change w-(a:𝓞 K) = t*b at hb
  change t^2 ∣ w-(a:𝓞 K)*r^i
  convert dvd_sub hv (hx.mul_left (a:𝓞 K)) using 1
  linear_combination hb

/-- §4, the boundary precision. For a p-th power of a local unit the
nonconstant part starts at order at least p+1. -/
theorem deep_power {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : 5 ≤ p)
    {w : 𝓞 K} (hw : ¬hr.toInteger-1 ∣ w) :
    ∃ a : ℤ, (hr.toInteger-1)^(p+1) ∣ w^p - a := by
  let t := hr.toInteger-1
  have prime : p.Prime := Fact.out
  obtain ⟨a,i,hi⟩ := match_two hr hp hw
  let y := (a:𝓞 K)*hr.toInteger^i
  have hd : t^(p+1) ∣ (w-y)^p :=
    (pow_dvd_pow t (show p+1 ≤ 2*p by omega)).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hi p)
  have he : t^(p+1) ∣ (p:𝓞 K)*(w-y) := by
    rw [show p+1 = (p-1)+2 by omega, pow_add]
    exact mul_dvd_mul (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hr).dvd hi
  have hz := prime.dvd_add_pow_sub_pow_of_dvd (w-y) y hd he
  refine ⟨a^p, ?_⟩
  rw [sub_add_cancel,show y^p = (a:𝓞 K)^p by
    unfold y; rw [mul_pow,pow_right_comm,hr.toInteger_isPrimitiveRoot.pow_eq_one,one_pow,mul_one]] at hz
  simpa only [Int.cast_pow] using hz

theorem deep_rational {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : 5 ≤ p)
    {a : ℤ} (ha : (hr.toInteger-1)^p ∣ (a:𝓞 K)) : (p:ℤ)^2 ∣ a := by
  let t := hr.toInteger-1
  have hn := (int_test hr (by omega)).mp ((dvd_pow_self _ (by omega : p ≠ 0)).trans ha)
  obtain ⟨b,hb⟩ := hn
  have hrm := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hr
  have hd : (p:𝓞 K)*t ∣ (a:𝓞 K) := by
    apply Dvd.dvd.trans _ ha
    rw [← pow_sub_one_mul (by omega : p ≠ 0) t]
    exact mul_dvd_mul hrm.symm.dvd dvd_rfl
  rw [hb, Int.cast_mul, Int.cast_natCast, mul_dvd_mul_iff_left
    (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))] at hd
  rw [hb,pow_two]
  exact mul_dvd_mul dvd_rfl ((int_test hr (by omega)).mp hd)

end
end StrongFermat
#print axioms StrongFermat.deep_power
