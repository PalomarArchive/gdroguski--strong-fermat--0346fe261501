module

public import SmallPID
public import StrongFermat
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open NumberField Finset Polynomial
open scoped NumberField
namespace StrongFermat
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

/-- Distinct p-th roots can collide only at primes over p. -/
theorem root_diff_dvd {R : Type*} [CommRing R] [IsDomain R]
    {r s : R} (hr : r^p = 1) (hs : s^p = 1) (hne : r ≠ s) :
    r - s ∣ (p : R) := by
  let q := Ideal.Quotient.mk (Ideal.span {r-s})
  have he : q r = q s := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hg : (∑ i ∈ range p, r^i * s^(p-1-i)) = 0 := by
    exact (mul_eq_zero.mp ((geom_sum₂_mul r s p).trans (by rw [hr, hs, sub_self]))).resolve_right
      (sub_ne_zero.mpr hne)
  have h := congrArg q hg
  rw [map_sum, map_zero] at h
  simp only [map_mul, map_pow, he, geom_sum₂_self] at h
  have ht := congrArg (fun x => x * q s) h
  change (p : R ⧸ Ideal.span {r-s}) * q s^(p-1) * q s = 0 * q s at ht
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos,
      ← map_pow, hs, map_one, mul_one, zero_mul] at ht
  rw [← Ideal.Quotient.eq_zero_iff_dvd, map_natCast]
  exact ht

/-- Homogeneous factorization indexed by all integral primitive roots. -/
theorem full_product (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (x y : 𝓞 K) (hy : y ≠ 0) :
    (∏ r ∈ primitiveRoots p (𝓞 K), (x - y*r)) =
      ∑ i ∈ range p, x^i * y^(p-1-i) := by
  let f := algebraMap (𝓞 K) K
  have hinj : Function.Injective f := NumberField.RingOfIntegers.coe_injective
  have hp : p.Prime := Fact.out
  have hζ := (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger_isPrimitiveRoot
  have hc := hζ.card_primitiveRoots.trans (Nat.totient_prime hp)
  have hfy : f y ≠ 0 := (map_ne_zero_iff f hinj).mpr hy
  have hlin : (∏ r ∈ primitiveRoots p (𝓞 K), (f x / f y - f r)) =
      ∑ i ∈ range p, (f x / f y)^i := by
    have H := congrArg (fun g => eval₂ f (f x / f y) g)
      (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [← eval_map, ← eval_map, map_cyclotomic, cyclotomic_prime, Polynomial.map_prod, eval_prod] at H
    simpa [eval_finsetSum] using H.symm
  apply hinj
  rw [map_prod, map_sum]
  simp only [map_sub, map_mul, map_pow]
  calc
    _ = ∏ r ∈ primitiveRoots p (𝓞 K), f y * (f x / f y - f r) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [mul_sub, mul_div_cancel₀ _ hfy]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hc, hlin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have hex : p - 1 = i + (p-1-i) := by omega
      rw [div_pow, show f y^(p-1) = f y^i * f y^(p-1-i) by rw [← pow_add, ← hex]]
      field_simp

theorem no_p_div_z (hp5 : 5 ≤ p) {x y z : ℤ} {e : ℕ}
    (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ range p, x^i * y^(p-1-i)) = (p : ℤ)^e * z^p) :
    IsCoprime z (p : ℤ) := by
  have hp : p.Prime := Fact.out
  apply IsCoprime.symm
  apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
  rintro ⟨w, hw⟩
  rw [hw, mul_pow, ← mul_assoc, ← pow_add] at h
  have := ramification_le_one hp hp5 hcp h
  omega


/-- The nonzero factors after removing the ramified factor are pairwise coprime. -/
theorem coprime_factor {R : Type*} [CommRing R] [IsDomain R]
    {x y r s d t a b : R} (hxy : IsCoprime x y) (hap : IsCoprime a (p : R))
    (hr : r^p = 1) (hs : s^p = 1) (hrs : r ≠ s)
    (ha : x - y*r = d*a) (hb : x - y*s = t*b) : IsCoprime a b := by
  have hc : IsCoprime (x - y*r) y := by simpa using hxy
  rw [ha] at hc
  have hu := hap.of_isCoprime_of_dvd_right (root_diff_dvd hr hs hrs)
  have hv := (hc.of_mul_left_right.mul_right hu).mul_add_right_right d
  rw [← ha, show x - y*r + y*(r-s) = x-y*s by ring, hb] at hv
  exact hv.of_mul_right_right

/-- §4, global ideal descent for both small primes. All signed bases are allowed.
The factor (x-y*r)/(1-r)^e is a p-th power up to a global unit. -/
theorem small_power_factor (p : ℕ) [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {x y z : ℤ} {e : ℕ} (hy : y ≠ 0) (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ range p, x^i * y^(p-1-i)) = (p : ℤ)^e * z^p)
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ p) :
    ∃ (unit : (𝓞 K)ˣ) (w : 𝓞 K), (x : 𝓞 K) - y*ζ = (1-ζ)^e * (w^p * unit) := by
  classical
  let : IsPrincipalIdealRing (𝓞 K) := small_pid p K hp
  have prime : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by omega
  have he := ramification_le_one prime hp5 hcp h
  have hz : IsCoprime (z : 𝓞 K) (p : 𝓞 K) := by
    simpa using (no_p_div_z hp5 hcp h).intCast (R := 𝓞 K)
  have hxy : IsCoprime (x : 𝓞 K) (y : 𝓞 K) :=
    (Int.isCoprime_iff_nat_coprime.mpr hcp).intCast
  let S := primitiveRoots p (𝓞 K)
  have hm : ζ ∈ S := (mem_primitiveRoots prime.pos).mpr hζ
  have hdiv : ∀ a ∈ S, (1-a)^e ∣ (x : 𝓞 K) - y*a := by
    intro a ha
    have hr := (mem_primitiveRoots prime.pos).mp ha
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simp
    rw [pow_one]
    have hpdiv : (p : ℤ) ∣ x ^ p - y ^ p := by
      rw [← geom_sum₂_mul,h,pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hd := dvd_sub (dvd_add hpdiv (Int.prime_dvd_pow_self_sub prime y))
      (Int.prime_dvd_pow_self_sub prime x)
    ring_nf at hd
    have hlin : (p : 𝓞 K) ∣ (x : 𝓞 K)-y := by
      simpa using (map_dvd (Int.castRingHom (𝓞 K)) hd)
    have hram := root_diff_dvd (one_pow p) hr.pow_eq_one (hr.ne_one prime.one_lt).symm
    rw [show (x : 𝓞 K) - y*a = (x-y) + y*(1-a) by ring]
    exact dvd_add (hram.trans hlin) (dvd_mul_left _ _)
  choose! u hu using hdiv
  have hprod : (∏ a ∈ S, u a) = (z : 𝓞 K)^p := by
    have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr prime.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero e hp0)
    have hram : (∏ a ∈ S, (1-a)) = (p : 𝓞 K) := by
      simpa [S] using full_product p K 1 1 one_ne_zero
    calc
      _ = ∏ a ∈ S, (1-a)^e * u a := by rw [prod_mul_distrib, prod_pow, hram]
      _ = ∏ a ∈ S, ((x : 𝓞 K) - y*a) := prod_congr rfl fun a ha => (hu a ha).symm
      _ = _ := by
        rw [show S = primitiveRoots p (𝓞 K) from rfl, full_product p K x y (by exact_mod_cast hy)]
        exact_mod_cast h
  have hd : IsCoprime (u ζ) (p : 𝓞 K) := by
    have hdv := Finset.dvd_prod_of_mem u hm
    rw [hprod] at hdv
    exact hz.pow_left.of_isCoprime_of_dvd_left hdv
  have hpair : IsCoprime (u ζ) (∏ a ∈ S.erase ζ, u a) := by
    apply IsCoprime.prod_right
    intro a ha
    obtain ⟨hna, ham⟩ := Finset.mem_erase.mp ha
    exact coprime_factor hxy hd hζ.pow_eq_one ((mem_primitiveRoots prime.pos).mp ham).pow_eq_one
      hna.symm (hu ζ hm) (hu a ham)
  obtain ⟨w, unit, hw⟩ := exists_associated_pow_of_mul_eq_pow' hpair
    ((Finset.mul_prod_erase S u hm).trans hprod)
  exact ⟨unit, w, by rw [hw, ← hu ζ hm]⟩

end StrongFermat

#print axioms StrongFermat.small_power_factor
