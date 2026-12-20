module

public import SmallPID
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

namespace StrongFermat

noncomputable section

abbrev Classes (p : ℕ) (K : Type*) [Field K] [NumberField K] :=
  (𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) p).range

/-- Count the classes using the finite torsion generator and Dirichlet's
fundamental units. The representatives below are used only for the bound. -/
theorem unit_classes (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Finite (Classes p K) ∧ Nat.card (Classes p K) ≤ p ^ ((p-1)/2) := by
  let N := (powMonoidHom (α := (𝓞 K)ˣ) p).range
  let q := QuotientGroup.mk' N
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := torsion K)
  let f : Fin p × (Fin (rank K) → Fin p) → Classes p K :=
    fun t => q τ.val ^ t.1.val * ∏ i, q (fundSystem K i) ^ (t.2 i).val
  let rem (a : ℤ) : Fin p :=
    ⟨(a % p).toNat, by
      have := Int.emod_lt_of_pos a (show 0 < (p:ℤ) by omega)
      omega⟩
  have he (x : (𝓞 K)ˣ) (a : ℤ) : q x ^ (rem a).val = q x ^ a := by
    have hpow : q x ^ (p : ℤ) = 1 := by
      rw [zpow_natCast, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨x, rfl⟩
    rw [zpow_eq_zpow_emod a hpow, ← zpow_natCast]
    congr 1
    exact Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N c
    obtain ⟨⟨t, v⟩, hx, _⟩ := exist_unique_eq_mul_prod K x
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hτ t)
    refine ⟨(rem a, fun i => rem (v i)), ?_⟩
    change x = t.val * ∏ i, fundSystem K i ^ v i at hx
    rw [← ha, Subgroup.coe_zpow] at hx
    change q τ.val ^ (rem a).val * (∏ i, q (fundSystem K i) ^ (rem (v i)).val) = q x
    rw [hx, map_mul, map_prod, map_zpow, he]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (he _ _).trans (map_zpow q _ _).symm)
  have : Finite (Classes p K) := Finite.of_surjective f hs
  refine ⟨this, (Nat.card_le_card_of_surjective f hs).trans ?_⟩
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, mul_comm, ← pow_succ]
  have hr := card_add_two_mul_card_eq_rank K
  rw [IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K hp,
      IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime (Fact.out : p.Prime)] at hr
  have heq : rank K + 1 = (p-1)/2 := by
    rw [rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K hp]
    omega
  rw [heq]

end
end StrongFermat

#print axioms StrongFermat.unit_classes
