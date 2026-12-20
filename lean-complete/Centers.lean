module

public import Cross
public import CenterAlgebra

@[expose] public section

open NumberField
open scoped NumberField
namespace StrongFermat
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

theorem int_test {ζ : K} (hr : IsPrimitiveRoot ζ p) (h2 : p ≠ 2) {a : ℤ} :
    hr.toInteger-1 ∣ (a:𝓞 K) ↔ (p:ℤ) ∣ a := by
  have hn := hr.norm_toInteger_sub_one_of_prime_ne_two' h2
  have hprime : Prime (Algebra.norm ℤ (hr.toInteger-1)) := by
    rw [hn]
    exact Nat.prime_iff_prime_int.mp Fact.out
  rw [← Ideal.norm_dvd_iff hprime, hn]

theorem ramified_linear {x y z : ℤ}
    (h : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^1 * z^p) :
    (p:ℤ) ∣ x-y := by
  have prime : p.Prime := Fact.out
  have hd : (p : ℤ) ∣ x ^ p - y ^ p := by
    rw [← geom_sum₂_mul,h,pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hx := dvd_sub (dvd_add hd (Int.prime_dvd_pow_self_sub prime y))
    (Int.prime_dvd_pow_self_sub prime x)
  ring_nf at hx
  exact hx

/-- §4, the three residues. The pair of opposite embeddings and their
doubles replace the cubic logarithm computation. -/
theorem centers (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp : p = 5 ∨ p = 7) {x y z : ℤ} {e : ℕ} (hy : y ≠ 0)
    (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^e * z^p) :
    (e=0 ∧ ((p:ℤ) ∣ x ∨ (p:ℤ) ∣ y ∨ (p:ℤ) ∣ x+y)) ∨
    (e=1 ∧ (p:ℤ)^2 ∣ x-y) := by
  have prime : p.Prime := Fact.out
  have he := ramification_le_one prime (by omega) hcp h
  have hr := IsCyclotomicExtension.zeta_spec p ℚ K
  let r := hr.toInteger
  let s := hr.inv.toInteger
  let t := r-1
  have hrs : r*s = 1 := RingOfIntegers.ext (mul_inv_cancel₀ (hr.ne_zero (by omega)))
  have ht : Prime t := hr.zeta_sub_one_prime'
  have ram := (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hr).dvd
  have h4 : t^4 ∣ (p:𝓞 K) := (pow_dvd_pow t (show 4 ≤ p-1 by omega)).trans ram
  have test (a : ℤ) : t ∣ (a:𝓞 K) ↔ (p:ℤ) ∣ a := int_test hr (by omega)
  obtain ⟨A,B,C,D,hA,hB,hC,hD,hdiv⟩ := four_factors hp hy hcp h hr
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    simp only [pow_zero, one_mul] at hA hB hC hD
    have H := (h4.trans hdiv).mul_left (r^2)
    rw [unramified_identity hrs hA hB hC hD] at H
    have H' : t^3*t ∣ t^3*((r+1)*((x:𝓞 K)*y*(x+y))) := by
      rw [← pow_succ]
      convert H using 1
      unfold t
      ring
    have hd := (mul_dvd_mul_iff_left (pow_ne_zero 3 ht.ne_zero)).mp H'
    have hunit := (cyclo_units hr.toInteger_isPrimitiveRoot (by omega)).1
    rw [add_comm r 1,hunit.dvd_mul_left] at hd
    have hi : (p:ℤ) ∣ x*y*(x+y) := (test _).mp (by push_cast; exact hd)
    have hpi := Nat.prime_iff_prime_int.mp prime
    rcases hpi.dvd_or_dvd hi with h1|h1
    · exact (hpi.dvd_or_dvd h1).imp_right Or.inl
    · exact Or.inr (Or.inr h1)
  · right
    refine ⟨rfl,?_⟩
    simp only [pow_one] at hA hB hC hD
    have H' : (p:𝓞 K)*t^3 ∣ t^3*(r+1)*(A^2*D-B^2*C) := by
      obtain ⟨a,ha⟩ := hdiv
      rw [ha]
      exact ⟨(r+1)*a, by ring⟩
    change (p:𝓞 K)*t^3 ∣ (r-1)^3*(r+1)*(A^2*D-B^2*C) at H'
    rw [ramified_identity hrs hA hB hC hD] at H'
    obtain ⟨m,hm⟩ := ramified_linear h
    have hm' : (x:𝓞 K)-y = p*(m:𝓞 K) := by exact_mod_cast hm
    have h1 : (p:𝓞 K)*t^3 ∣ 2*r^2*((x:𝓞 K)-y)^3 := by
      rw [hm',mul_pow]
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_left
      rw [show (p:𝓞 K)^3 = p*p^2 by ring]
      rw [pow_two (p:𝓞 K)]
      exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left ((pow_dvd_pow t (show 3 ≤ 4 by decide)).trans h4) _)
    have h2 := (dvd_sub_right h1).mp H'
    rw [hm'] at h2
    have h3 : ((p:𝓞 K)*t^2)*t ∣ (p*t^2)*((m:𝓞 K)*(r^2+4*r+1)*x*y) := by
      rw [mul_assoc (p:𝓞 K) (t^2) t, ← pow_succ]
      convert h2 using 1
      unfold t
      ring
    have h4' := (mul_dvd_mul_iff_left (mul_ne_zero
      (Nat.cast_ne_zero.mpr prime.ne_zero) (pow_ne_zero 2 ht.ne_zero))).mp h3
    have hxy : ¬ (p:ℤ) ∣ x ∨ ¬ (p:ℤ) ∣ y := by
      by_contra! hbad
      exact Nat.not_coprime_of_dvd_of_dvd prime.one_lt (Int.natCast_dvd.mp hbad.1)
        (Int.natCast_dvd.mp hbad.2) hcp
    have hpdiv : (p:ℤ) ∣ x-y := ⟨m,hm⟩
    have hnx : ¬t ∣ (x:𝓞 K) := by
      rw [test]
      exact fun ha => hxy.elim (fun h => h ha) (fun h => h ((dvd_sub_right ha).mp hpdiv))
    have hny : ¬t ∣ (y:𝓞 K) := by
      rw [test]
      exact fun ha => hnx ((test x).mpr ((dvd_sub_left ha).mp hpdiv))
    have hnc : ¬t ∣ r^2+4*r+1 := by
      intro hh
      have hh' : t ∣ (6:𝓞 K) := by
        convert dvd_sub hh (dvd_mul_right t (r+5)) using 1
        unfold t
        ring
      have hi := (test 6).mp (by simpa using hh')
      rcases hp with rfl|rfl <;> norm_num at hi
    have hd := (ht.dvd_or_dvd ((ht.dvd_or_dvd ((ht.dvd_or_dvd h4').resolve_right hny)).resolve_right hnx)).resolve_right hnc
    rw [hm,pow_two]
    exact mul_dvd_mul dvd_rfl ((test m).mp hd)

end
end StrongFermat
#print axioms StrongFermat.centers
