module

public import Boundary

@[expose] public section

open NumberField
open scoped NumberField
namespace StrongFermat
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

/-- At a linear expression in ζ, the first two rational digits are determined
by the congruence modulo (ζ-1)^(p+1). -/
theorem linear_depth {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : 5 ≤ p)
    {x y : ℤ} (h : (hr.toInteger-1)^(p+1) ∣ (x:𝓞 K)-y*hr.toInteger) :
    (p:ℤ)^2 ∣ x ∧ (p:ℤ)^2 ∣ y := by
  let r := hr.toInteger
  let t := r-1
  have ht := hr.zeta_sub_one_prime'
  have prime : p.Prime := Fact.out
  have hc : Nat.Coprime 2 p :=
    (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  obtain ⟨f,hf⟩ := move_root hr (hr.toInteger_isPrimitiveRoot.pow_of_coprime 2 hc)
  have he := map_dvd f h
  rw [map_pow,map_sub,hf,map_one,map_sub,map_intCast,map_mul,map_intCast,hf] at he
  have hd : t^(p+1) ∣ (x:𝓞 K)-y*r^2 :=
    (pow_dvd_pow_of_dvd (by unfold t; simpa using sub_dvd_pow_sub_pow r 1 2) (p+1)).trans he
  have ht' : t^p*t ∣ (y:𝓞 K)*r*t := by
    rw [← pow_succ]
    convert dvd_sub h hd using 1
    unfold r t
    ring
  have hy : t^p ∣ (y:𝓞 K) := by
    have hu := hr.toInteger_isPrimitiveRoot.isUnit prime.ne_zero
    exact hu.dvd_mul_right.mp ((mul_dvd_mul_iff_right ht.ne_zero).mp ht')
  have hx : t^p ∣ (x:𝓞 K) :=
    (dvd_sub_left (hy.mul_right r)).mp ((pow_dvd_pow t (by omega : p ≤ p+1)).trans h)
  exact ⟨deep_rational hr hp hx,deep_rational hr hp hy⟩

/-- In a nonramified chart the unit denominator is a+bζ. If the normalized
factor reduces to a nonzero integer, Kummer's lemma and the boundary
calculation give both a global root and two integer congruences. -/
theorem unit_chart {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : p = 5 ∨ p = 7)
    {x y z : ℤ} (hy : y ≠ 0) (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^0 * z^p)
    (a b c : ℤ) (hc : IsCoprime c (p:ℤ))
    (hd : IsUnit ((a:𝓞 K)+b*hr.toInteger))
    (hclose : (p:𝓞 K) ∣ (x:𝓞 K) - y*hr.toInteger - (a+b*hr.toInteger)*c) :
    (∃ W : 𝓞 K, (x:𝓞 K)-y*hr.toInteger = (a+b*hr.toInteger)*W^p) ∧
    (∃ m : ℤ, (p:ℤ)^2 ∣ x-a*m ∧ (p:ℤ)^2 ∣ y+b*m) := by
  let r := hr.toInteger
  let d := (a:𝓞 K)+b*r
  obtain ⟨v,hv⟩ := (show d ∣ (x:𝓞 K)-y*r from hd.dvd)
  have hvc : (p:𝓞 K) ∣ v-c := by
    rw [hv,← mul_sub] at hclose
    exact hd.dvd_mul_left.mp hclose
  have assoc : ∃ w : 𝓞 K, Associated (w^p) v := by
    obtain ⟨u,w,hw⟩ := small_power_factor p hp K hy hcp h r hr.toInteger_isPrimitiveRoot
    rw [hv,pow_zero,one_mul] at hw
    refine ⟨w,?_⟩
    exact (show Associated (w^p) (d*v) from ⟨u,hw.symm⟩).trans
      (show Associated v (d*v) from ⟨hd.unit,mul_comm _ _⟩).symm
  obtain ⟨W,rfl⟩ := unmask_power hp hc hvc assoc
  refine ⟨⟨W,hv⟩,?_⟩
  have hn : ¬r-1 ∣ W := by
    intro ht
    have hh := ht.trans (dvd_pow_self W (Fact.out : p.Prime).ne_zero)
    have hcc := (dvd_sub_right hh).mp (hr.toInteger_sub_one_dvd_prime'.trans hvc)
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
      (hc.symm.isUnit_of_dvd ((int_test hr (by omega)).mp hcc))
  obtain ⟨m,hm⟩ := deep_power hr (by omega) hn
  refine ⟨m,linear_depth hr (by omega) ?_⟩
  convert hm.mul_left d using 1
  push_cast
  change (x:𝓞 K)-a*m-(y+b*m)*r = d*(W^p-m)
  unfold d at *
  linear_combination hv

theorem ram_chart {ζ : K} (hr : IsPrimitiveRoot ζ p) (hp : p = 5 ∨ p = 7)
    {x y z : ℤ} (hy : y ≠ 0) (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^1 * z^p)
    (hd : (p:ℤ)^2 ∣ x-y) :
    ∃ W : 𝓞 K, (x:𝓞 K)-y*hr.toInteger = (1-hr.toInteger)*W^p := by
  let r := hr.toInteger
  obtain ⟨u,w,hw⟩ := small_power_factor p hp K hy hcp h r hr.toInteger_isPrimitiveRoot
  rw [pow_one] at hw
  have hn : ¬(p:ℤ) ∣ y := by
    intro hy'
    have hxy := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans hd
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
      (Int.isCoprime_iff_nat_coprime.mpr hcp |>.isUnit_of_dvd' ((dvd_sub_left hy').mp hxy) hy')
  have hclose : (p:𝓞 K) ∣ w^p * (u:𝓞 K) - y := by
    have hne : 1-r ≠ 0 := sub_ne_zero.mpr (hr.toInteger_isPrimitiveRoot.ne_one
      (Fact.out : p.Prime).one_lt).symm
    rw [← mul_dvd_mul_iff_left hne]
    have ht : 1-r ∣ (p:𝓞 K) := by simpa [r] using hr.toInteger_sub_one_dvd_prime'.neg_left
    have hdc : (p:𝓞 K)^2 ∣ (x:𝓞 K)-y := by
      simpa using map_dvd (Int.castRingHom (𝓞 K)) hd
    rw [pow_two] at hdc
    convert (mul_dvd_mul ht (dvd_refl _)).trans hdc using 1
    linear_combination -hw
  have hc := ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd.mpr hn).symm
  obtain ⟨W,hW⟩ := unmask_power hp hc hclose ⟨w,u,rfl⟩
  exact ⟨W,by rw [hW]; exact hw⟩


/-- §4, all heights. The second and third alternatives are the two
orientations of the chart where one base vanishes modulo p. -/
theorem small_branches (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp : p = 5 ∨ p = 7)
    {x y z : ℤ} {e : ℕ} (hy : y ≠ 0) (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^e * z^p) :
    (e=1 ∧ (p:ℤ)^2 ∣ x-y ∧
      ∀ ζ : 𝓞 K, IsPrimitiveRoot ζ p → ∃ w : 𝓞 K, (x:𝓞 K)-y*ζ = (1-ζ)*w^p) ∨
    (e=0 ∧ (p:ℤ)^2 ∣ y ∧
      ∀ ζ : 𝓞 K, IsPrimitiveRoot ζ p → ∃ w : 𝓞 K, (x:𝓞 K)-y*ζ = w^p) ∨
    (e=0 ∧ (p:ℤ)^2 ∣ x ∧
      ∀ ζ : 𝓞 K, IsPrimitiveRoot ζ p → ∃ w : 𝓞 K, (x:𝓞 K)-y*ζ = (-ζ)*w^p) ∨
    (e=0 ∧ (p:ℤ)^2 ∣ x+y ∧
      ∀ ζ : 𝓞 K, IsPrimitiveRoot ζ p → ∃ w : 𝓞 K, (x:𝓞 K)-y*ζ = (-1-ζ)*w^p) := by
  have hr := IsCyclotomicExtension.zeta_spec p ℚ K
  let r := hr.toInteger
  have prime := Nat.prime_iff_prime_int.mp (show p.Prime from Fact.out)
  have hc : ¬(p:ℤ) ∣ x ∨ ¬(p:ℤ) ∣ y := by
    by_contra! hbad
    exact prime.not_isUnit ((Int.isCoprime_iff_nat_coprime.mpr hcp).isUnit_of_dvd' hbad.1 hbad.2)
  have tr (a : ℤ) (ha : (p:ℤ) ∣ a) : (p:𝓞 K) ∣ (a:𝓞 K) := by
    simpa using map_dvd (Int.castRingHom (𝓞 K)) ha
  have transfer (a b : ℤ) (hw : ∃ W : 𝓞 K, (x:𝓞 K)-y*r = (a+b*r)*W^p)
      (s : 𝓞 K) (hs : IsPrimitiveRoot s p) :
      ∃ W : 𝓞 K, (x:𝓞 K)-y*s = (a+b*s)*W^p := by
    obtain ⟨W,hW⟩ := hw
    obtain ⟨f,hf⟩ := move_root hr hs
    exact ⟨f W, by simpa [r,hf] using congrArg f hW⟩
  rcases centers K hp hy hcp h with ⟨rfl,hx|hy'|hs⟩|⟨rfl,hd⟩
  · have hyc := (prime.coprime_iff_not_dvd.mpr (hc.resolve_left (not_not.mpr hx))).symm
    have hu : IsUnit ((0:ℤ) + ((-1:ℤ):𝓞 K)*r) := by
      simpa using hr.toInteger_isPrimitiveRoot.isUnit (by omega)
    have hcl : (p:𝓞 K) ∣ (x:𝓞 K) - y*r - ((0:ℤ)+((-1:ℤ):𝓞 K)*r)*y := by
      convert tr x hx using 1
      push_cast
      ring
    obtain ⟨hw,m,hm,_⟩ := unit_chart hr hp hy hcp h 0 (-1) y hyc hu hcl
    exact Or.inr (Or.inr (Or.inl ⟨rfl,by simpa using hm,by simpa using transfer 0 (-1) hw⟩))
  · have hxc := (prime.coprime_iff_not_dvd.mpr (hc.resolve_right (not_not.mpr hy'))).symm
    have hcl : (p:𝓞 K) ∣ (x:𝓞 K) - y*r - ((1:ℤ)+((0:ℤ):𝓞 K)*r)*x := by
      convert ((tr y hy').mul_right r).neg_right using 1
      push_cast
      ring
    obtain ⟨hw,m,_,hm⟩ := unit_chart hr hp hy hcp h 1 0 x hxc (by simp) hcl
    exact Or.inr (Or.inl ⟨rfl,by simpa using hm,by simpa using transfer 1 0 hw⟩)
  · have hn : ¬(p:ℤ) ∣ y := by
      intro hd
      exact hc.elim (fun hnx => hnx ((dvd_add_left hd).mp hs)) (fun hny => hny hd)
    have hyc := (prime.coprime_iff_not_dvd.mpr hn).symm
    have hu : IsUnit (((-1:ℤ):𝓞 K) + ((-1:ℤ):𝓞 K)*r) := by
      simpa [r,neg_add,add_comm] using (cyclo_units hr.toInteger_isPrimitiveRoot (by omega)).1.neg
    have hcl : (p:𝓞 K) ∣ (x:𝓞 K) - y*r - (((-1:ℤ):𝓞 K)+((-1:ℤ):𝓞 K)*r)*y := by
      convert tr (x+y) hs using 1
      push_cast
      ring
    obtain ⟨hw,m,hm,hm'⟩ := unit_chart hr hp hy hcp h (-1) (-1) y hyc hu hcl
    have hsum : (p:ℤ)^2 ∣ x+y := by
      convert dvd_add hm hm' using 1
      ring
    exact Or.inr (Or.inr (Or.inr ⟨rfl,hsum,by simpa [sub_eq_add_neg] using transfer (-1) (-1) hw⟩))
  · have hw := ram_chart hr hp hy hcp h hd
    exact Or.inl ⟨rfl,hd,by simpa [sub_eq_add_neg] using transfer 1 (-1) (by simpa [sub_eq_add_neg] using hw)⟩

end
end StrongFermat
#print axioms StrongFermat.small_branches
