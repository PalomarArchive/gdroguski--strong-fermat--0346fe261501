module

public import UnitClasses
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open NumberField Finset
open scoped NumberField

namespace StrongFermat
noncomputable section


variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

def AtDepth (t a : R) (n : ℕ) : Prop :=
  t^n ∣ a-1 ∧ ¬ t^(n+1) ∣ a-1

/-- A p-th power congruent to one at the ramified prime is one modulo p. -/
theorem lift_to_p {t w : R} (ht : Prime t) (ram : Associated (t^(p-1)) (p:R))
    (h : t ∣ w^p-1) : (p:R) ∣ w^p-1 := by
  have hp : p.Prime := Fact.out
  have hd : t ∣ (p:R) := (dvd_pow_self _ (show p-1 ≠ 0 by have := hp.one_lt; omega)).trans ram.dvd
  have hw : t ∣ (w-1)^p := by
    have H := add_pow_prime_eq hp (w-1) 1
    rw [sub_add_cancel, one_pow, mul_one] at H
    rw [H, add_right_comm, add_sub_cancel_right] at h
    exact (dvd_add_left ((hd.mul_right _).mul_right _)).mp h
  have hf : (p:R) ∣ (w-1)^p :=
    ram.symm.dvd.trans ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_dvd_pow_of_dvd (ht.dvd_of_dvd_pow hw) p))
  simpa only [sub_add_cancel, one_pow] using
    hp.dvd_add_pow_sub_pow_of_dvd (w-1) 1 hf (dvd_mul_right _ _)

theorem depth_root {t a : R} {n : ℕ} (ht : Prime t)
    (ram : Associated (t^(p-1)) (p:R)) (h : AtDepth t a n)
    (hn : 0 < n) (hlt : n < p-1) :
    IsPrimitiveRoot (Ideal.Quotient.mk (Ideal.span {t^(n+1)}) a) p := by
  have ha := (dvd_pow_self t hn.ne').trans h.1
  have hap : (p:R) ∣ a^p-1 :=
    lift_to_p ht ram (by simpa using ha.trans (sub_dvd_pow_sub_pow a 1 p))
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_prime_iff, ← map_pow, ← map_one (Ideal.Quotient.mk _)]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ne_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨(pow_dvd_pow _ hlt).trans (ram.dvd.trans hap), h.2⟩

theorem near_of_depth {t a : R} {n : ℕ} (h : AtDepth t a n)
    {m : ℕ} (hm : m ≤ n) : Ideal.Quotient.mk (Ideal.span {t^m}) a = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ hm).trans h.1

theorem primary_congr {t : R} (ht : Prime t) (ram : Associated (t^(p-1)) (p:R))
    {a b : Rˣ} (ha : t ∣ (a:R)-1) (hb : t ∣ (b:R)-1)
    (he : (QuotientGroup.mk' (powMonoidHom (α := Rˣ) p).range) a =
          (QuotientGroup.mk' (powMonoidHom (α := Rˣ) p).range) b) :
    (p:R) ∣ (b:R) - a := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, MonoidHom.mem_range] at he
  obtain ⟨w, hw⟩ := he
  rw [powMonoidHom_apply] at hw
  have heq : (b:R) - a = (a:R)*((w:R)^p-1) := by
    have hh : b = a * w^p := by rw [hw, mul_inv_cancel_left]
    rw [hh, Units.val_mul, Units.val_pow_eq_pow_val, mul_sub, mul_one]
  rw [heq, a.isUnit.dvd_mul_left]
  apply lift_to_p ht ram
  rw [← a.isUnit.dvd_mul_left, ← heq]
  simpa using dvd_sub hb ha

/-- A full set of distinguishable principal-unit residues detects global
p-th powers, because Dirichlet's theorem bounds the number of classes. -/
theorem full_residues {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp : 2 < p)
    {t : 𝓞 K} (ht : Prime t) (ram : Associated (t^(p-1)) (p:𝓞 K))
    {ι : Type*} [Fintype ι] (size : Fintype.card ι = p^((p-1)/2))
    (F : ι → (𝓞 K)ˣ) (near : ∀ i, t ∣ (F i : 𝓞 K)-1)
    (sep : ∀ i j, (p:𝓞 K) ∣ (F j : 𝓞 K) - F i → i = j)
    (base : ∃ i, F i = 1) :
    (∀ u : (𝓞 K)ˣ, (p:𝓞 K) ∣ (u:𝓞 K)-1 → ∃ w : (𝓞 K)ˣ, w^p = u) ∧
    (∀ u : (𝓞 K)ˣ, ∃ i, ∃ w : (𝓞 K)ˣ, u = F i * w^p) := by
  classical
  obtain ⟨hf, bound⟩ := unit_classes p hp K
  let : Fintype (Classes p K) := Fintype.ofFinite _
  let q := QuotientGroup.mk' (powMonoidHom (α := (𝓞 K)ˣ) p).range
  let f : ι → Classes p K := fun i => q (F i)
  have hinj : Function.Injective f := fun i j he => sep i j (primary_congr ht ram (near i) (near j) he)
  have hb : Fintype.card (Classes p K) ≤ Fintype.card ι := by
    rw [size, ← Nat.card_eq_fintype_card]
    exact bound
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hb⟩).2
  constructor
  case right =>
    intro u
    obtain ⟨i,hi⟩ := surj (q u)
    change q (F i) = q u at hi
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, MonoidHom.mem_range] at hi
    obtain ⟨w, hw⟩ := hi
    rw [powMonoidHom_apply] at hw
    exact ⟨i,w,by rw [hw,mul_inv_cancel_left]⟩
  intro u h
  obtain ⟨j, hj⟩ := surj (q u)
  obtain ⟨i, hi⟩ := base
  have hu : t ∣ (u:𝓞 K) - 1 :=
    (dvd_pow_self t (show p-1 ≠ 0 by omega)).trans (ram.dvd.trans h)
  have hd := primary_congr ht ram (near j) hu hj
  have eq : j = i := by
    apply sep
    rw [hi, Units.val_one]
    simpa using dvd_sub hd h
  change q (F j) = q u at hj
  rw [eq, hi, map_one] at hj
  exact MonoidHom.mem_range.mp ((QuotientGroup.eq_one_iff u).mp hj.symm)

end
end StrongFermat
#print axioms StrongFermat.full_residues
