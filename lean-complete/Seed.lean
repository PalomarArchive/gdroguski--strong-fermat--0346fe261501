module

public import PowerCases

@[expose] public section

open NumberField StrongFermat.SmallResidues
open scoped NumberField

namespace StrongFermat
noncomputable section

variable {p : ℕ} {K : Type*} [Field K] [NumberField K]

def U (b : Branch) (x y r : K) : K :=
  match b with
  | .ram => (x-y*r)/(1-r)
  | .unit => (x-y*r)/(-1-r)
  | .zero => y-x*r

def displacement (b : Branch) (x y : ℤ) : ℤ :=
  match b with
  | .ram => x-y
  | .unit => x+y
  | .zero => x

/-- All data passed from §4 to the two-Jacobian argument, with the two
orientations of the zero case consolidated. -/
structure Seed (p : ℕ) (K : Type*) [Field K] where
  branch : Branch
  x : ℤ
  y : ℤ
  xn : x ≠ 0
  yn : y ≠ 0
  diff : x ≠ y
  opp : x ≠ -y
  cop : x.natAbs.Coprime y.natAbs
  unitY : ¬ (p:ℤ) ∣ y
  depth : (p:ℤ)^2 ∣ displacement branch x y
  powers : ∀ r : K, IsPrimitiveRoot r p → ∃ w : K, w^p = U branch (x:K) y r

theorem root_not_neg (hp : p.Prime) (hp5 : 5 ≤ p) {r : K} (hr : IsPrimitiveRoot r p) :
    -1-r ≠ 0 := by
  intro h
  have hh := hr.pow_eq_one
  rw [← sub_eq_zero.mp h,(hp.odd_of_ne_two (by omega)).neg_pow,one_pow] at hh
  norm_num at hh

/-- Any failure of the ordered theorem yields a normalized seed. -/
theorem seed_of_input (p : ℕ) [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {x y z : ℤ} {e : ℕ} (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (hcp : x.natAbs.Coprime y.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) : Nonempty (Seed p K) := by
  have prime : p.Prime := Fact.out
  have hx : x ≠ 0 := by omega
  have hxy : x ≠ y := by omega
  have hxn : x ≠ -y := by omega
  have heq : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^e * z^p := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [geom_sum₂_mul,h]
    ring
  have hc : ¬(p:ℤ) ∣ x ∨ ¬(p:ℤ) ∣ y := by
    by_contra! hbad
    exact (Nat.prime_iff_prime_int.mp prime).not_isUnit
      ((Int.isCoprime_iff_nat_coprime.mpr hcp).isUnit_of_dvd' hbad.1 hbad.2)
  have reduce {a : ℤ} (ha : (p:ℤ)^2 ∣ a) : (p:ℤ) ∣ a :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha
  rcases small_branches K hp hy hcp heq with
    ⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩|⟨_,hd,hw⟩
  · have hn : ¬(p:ℤ) ∣ y := fun ha => hc.elim
      (fun hb => hb ((dvd_sub_left ha).mp (reduce hd))) (fun hb => hb ha)
    refine ⟨⟨.ram,x,y,hx,hy,hxy,hxn,hcp,hn,hd,?_⟩⟩
    intro r hr
    obtain ⟨w,he⟩ := hw _ hr.toInteger_isPrimitiveRoot
    refine ⟨w,(eq_div_iff (sub_ne_zero.mpr (hr.ne_one prime.one_lt).symm)).mpr ?_⟩
    simpa [mul_comm, show (algebraMap (𝓞 K) K) hr.toInteger = r from rfl] using (congrArg (algebraMap (𝓞 K) K) he).symm
  · have hn := hc.resolve_right (not_not.mpr (reduce hd))
    refine ⟨⟨.zero,y,x,hy,hx,hxy.symm,by omega,hcp.symm,hn,hd,?_⟩⟩
    intro r hr
    obtain ⟨w,he⟩ := hw _ hr.toInteger_isPrimitiveRoot
    exact ⟨w,by simpa [U, show (algebraMap (𝓞 K) K) hr.toInteger = r from rfl] using (congrArg (algebraMap (𝓞 K) K) he).symm⟩
  · have hn := hc.resolve_left (not_not.mpr (reduce hd))
    refine ⟨⟨.zero,x,y,hx,hy,hxy,hxn,hcp,hn,hd,?_⟩⟩
    intro r hr
    obtain ⟨w,he⟩ := hw _ hr.inv.toInteger_isPrimitiveRoot
    have H : (x:K)-y*r⁻¹ = -r⁻¹*(w:K)^p := by simpa [show (algebraMap (𝓞 K) K) hr.inv.toInteger = r⁻¹ from rfl] using congrArg (algebraMap (𝓞 K) K) he
    refine ⟨w,?_⟩
    have hn' := hr.ne_zero prime.ne_zero
    unfold U
    field_simp at H
    linear_combination H
  · have hn : ¬(p:ℤ) ∣ y := fun ha => hc.elim
      (fun hb => hb ((dvd_add_left ha).mp (reduce hd))) (fun hb => hb ha)
    refine ⟨⟨.unit,x,y,hx,hy,hxy,hxn,hcp,hn,hd,?_⟩⟩
    intro r hr
    obtain ⟨w,he⟩ := hw _ hr.toInteger_isPrimitiveRoot
    refine ⟨w,(eq_div_iff (root_not_neg prime (by omega) hr)).mpr ?_⟩
    simpa [mul_comm, show (algebraMap (𝓞 K) K) hr.toInteger = r from rfl] using (congrArg (algebraMap (𝓞 K) K) he).symm

end
end StrongFermat
#print axioms StrongFermat.seed_of_input
