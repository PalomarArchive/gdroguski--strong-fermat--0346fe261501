module

public import Kummer
public import Descent

@[expose] public section

open NumberField
open scoped NumberField
namespace StrongFermat
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]


/-- Use the integral power basis at ζ-1 to represent every residue by an integer. -/
theorem near_int {ζ : K} (hr : IsPrimitiveRoot ζ p) (x : 𝓞 K) :
    ∃ a : ℤ, hr.toInteger-1 ∣ x-a := by
  obtain ⟨a, ha⟩ := hr.subOneIntegralPowerBasis.exists_gen_dvd_sub x
  have he : hr.subOneIntegralPowerBasis.gen = hr.toInteger-1 := by
    rw [hr.subOneIntegralPowerBasis_gen]
    exact RingOfIntegers.ext rfl
  rw [he] at ha
  exact ⟨a, by simpa using ha⟩

theorem pow_near_int (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] (x : 𝓞 K) :
    ∃ a : ℤ, (p : 𝓞 K) ∣ x^p - a := by
  have hr := IsCyclotomicExtension.zeta_spec p ℚ K
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := near_int hr x
  have hram := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hr
  have hpow := hram.symm.dvd.trans ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_dvd_pow_of_dvd ha p))
  refine ⟨a^p, ?_⟩
  simpa using hp.dvd_add_pow_sub_pow_of_dvd (x-a) (a:𝓞 K) hpow (dvd_mul_right _ _)

/-- Descent modulo p for a unit having rational residue. -/
theorem kummer_rational (hp : p = 5 ∨ p = 7) (u : (𝓞 K)ˣ)
    {a : ℤ} (h : (p:𝓞 K) ∣ (u:𝓞 K) - a) :
    ∃ w : (𝓞 K)ˣ, w^p = u := by
  have prime : p.Prime := Fact.out
  have hr := IsCyclotomicExtension.zeta_spec p ℚ K
  have hn : ¬ (p:ℤ) ∣ a := by
    intro hd
    have hc : (p:𝓞 K) ∣ (a:𝓞 K) := by simpa using map_dvd (Int.castRingHom (𝓞 K)) hd
    have hd' := hr.toInteger_sub_one_dvd_prime'.trans ((dvd_sub_left hc).mp h)
    exact hr.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_unit hd' u.isUnit)
  have hc := (Nat.prime_iff_prime_int.mp prime).coprime_iff_not_dvd.mpr hn
  have hfer : (p:𝓞 K) ∣ (a:𝓞 K)^(p-1)-1 := by
    simpa using map_dvd (Int.castRingHom (𝓞 K)) (Int.prime_dvd_pow_sub_one prime hc.symm)
  have hu : (p:𝓞 K) ∣ ((u^(p-1) : (𝓞 K)ˣ):𝓞 K)-1 := by
    rw [Units.val_pow_eq_pow_val, ← sub_add_sub_cancel _ ((a:𝓞 K)^(p-1)) 1]
    exact dvd_add (h.trans (sub_dvd_pow_sub_pow _ _ _)) hfer
  obtain ⟨w, hw⟩ := kummer_one hp _ hu
  refine ⟨u / w, ?_⟩
  rw [div_pow, hw, div_eq_iff_eq_mul, mul_comm, pow_sub_one_mul prime.ne_zero]

/-- If a factor is pth-power up to a global unit and has nonzero integer
residue modulo p, then it is a genuine global pth power. -/
theorem unmask_power (hp : p = 5 ∨ p = 7) {a : ℤ} {b : 𝓞 K}
    (hc : IsCoprime a (p:ℤ)) (hb : (p:𝓞 K) ∣ b-a)
    (assoc : ∃ w : 𝓞 K, Associated (w^p) b) : ∃ w : 𝓞 K, w^p = b := by
  obtain ⟨w, u, rfl⟩ := assoc
  obtain ⟨c, hw⟩ := pow_near_int p w
  have hcu : (p:𝓞 K) ∣ (c:𝓞 K)*u - a := by
    simpa only [sub_mul, sub_sub_sub_cancel_left] using dvd_sub hb (hw.mul_right (u : 𝓞 K))
  have prime : p.Prime := Fact.out
  have hn : ¬(p:ℤ) ∣ c := by
    intro hd
    have hv : (p:𝓞 K) ∣ (c:𝓞 K) := by simpa using map_dvd (Int.castRingHom (𝓞 K)) hd
    have hz : (p:𝓞 K) ∣ (a:𝓞 K) := (dvd_sub_right (hv.mul_right _)).mp hcu
    have hac : IsCoprime (a:𝓞 K) (p:𝓞 K) := by simpa using hc.intCast (R := 𝓞 K)
    have hr := IsCyclotomicExtension.zeta_spec p ℚ K
    exact hr.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_unit hr.toInteger_sub_one_dvd_prime'
      (hac.symm.isUnit_of_dvd hz))
  obtain ⟨m,n,hm⟩ := ((Nat.prime_iff_prime_int.mp prime).coprime_iff_not_dvd.mpr hn).symm
  have hid : (m:𝓞 K)*c + (n:𝓞 K)*p = 1 := by exact_mod_cast hm
  have he : (p:𝓞 K) ∣ (u:𝓞 K) - ((m*a:ℤ):𝓞 K) := by
    rw [Int.cast_mul]
    convert dvd_add (hcu.mul_left (m:𝓞 K)) (dvd_mul_right (p:𝓞 K) (n*u)) using 1
    linear_combination -(u:𝓞 K)*hid
  obtain ⟨v,hv⟩ := kummer_rational hp u he
  exact ⟨w*v, by rw [mul_pow, ← Units.val_pow_eq_pow_val, hv]⟩

end
end StrongFermat

#print axioms StrongFermat.unmask_power
