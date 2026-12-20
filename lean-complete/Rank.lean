module

public import Centers
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

@[expose] public section
open Module NumberField
open scoped NumberField

namespace StrongFermat
noncomputable section



/-- Multiplication by λ cannot be onto the kernel of L if λ
kills a nonzero element of the source. This avoids counting all torsion. -/
theorem torsion_witness {R J V : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup J] [Module R J] [Module.Finite R J]
    [AddCommGroup V] [Module R V] [IsTorsionFree R V]
    (L : J →ₗ[R] V) {t : R} (ht : t ≠ 0) {D : J} (hd : D ≠ 0) (hD : t • D = 0) :
    ∃ T : J, L T = 0 ∧ ∀ x : J, t • x ≠ T := by
  have cancel (x : J) (h : L (t • x) = 0) : L x = 0 := by
    apply smul_right_injective V ht
    simpa [map_smul] using h
  by_contra! h
  let f : L.ker →ₗ[R] L.ker := LinearMap.lsmul R L.ker t
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := h y.val y.property
    have hh := cancel x (by rw [hx];exact y.property)
    exact ⟨⟨x,hh⟩,Subtype.ext hx⟩
  let d : L.ker := ⟨D,cancel D (by rw [hD,map_zero])⟩
  have hz : f d = f 0 := by rw [map_zero]; exact Subtype.ext hD
  have he := IsNoetherian.injective_of_surjective_endomorphism f hs hz
  exact hd (congrArg Subtype.val he)

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

theorem residue_distinct {ζ : K} (hr : IsPrimitiveRoot ζ p) (h2 : p ≠ 2)
    (i j : Fin p) (h : hr.toInteger-1 ∣ (i.val:𝓞 K) - j.val) :
    i = j := by
  have he : (p:ℤ) ∣ (i.val:ℤ) - j.val := by
    exact (int_test hr h2).mp (by push_cast; exact h)
  have heq : (i.val:ZMod p) = (j.val:ZMod p) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (i.val:ℤ) (j.val:ℤ) p).mpr (dvd_sub_comm.mp he)
    simpa using this
  have hva := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt,← Fin.ext_iff] at hva

/-- Abstract rank part of §5. Inputs are finite generation, nonzero
λ-torsion, and a descent map to unit classes separating J modulo λJ.
No Jacobian, descent map or logarithm is postulated as an axiom. -/
theorem descent_rank (hp : p = 5 ∨ p = 7) {ζ : K} (hr : IsPrimitiveRoot ζ p)
    {J V : Type*} [AddCommGroup J] [Module (𝓞 K) J] [Module.Finite (𝓞 K) J]
    [AddCommGroup V] [Module (𝓞 K) V] [IsTorsionFree (𝓞 K) V]
    (L : J →ₗ[𝓞 K] V)
    (D : J) (hd : D ≠ 0) (hD : (hr.toInteger-1) • D = 0)
    (ev : J → Classes p K)
    (desc : ∀ a b, ev a = ev b → ∃ x : J, (hr.toInteger-1) • x = a-b) :
    finrank (𝓞 K) L.range < (p-1)/2 := by
  classical
  let : IsPrincipalIdealRing (𝓞 K) := small_pid p K hp
  let t := hr.toInteger-1
  have ht : t ≠ 0 := hr.zeta_sub_one_prime'.ne_zero
  obtain ⟨T,ht0,hT⟩ := torsion_witness L ht hd hD
  let n := finrank (𝓞 K) L.range
  let E := (Module.finBasis (𝓞 K) L.range).equivFun
  let A := E.toLinearMap.comp L.rangeRestrict
  have hs : Function.Surjective A := E.surjective.comp
    (LinearMap.range_eq_top.mp L.range_rangeRestrict)
  let S := Fin n → Fin p
  let co (i : S) : Fin n → 𝓞 K := fun j => (i j).val
  choose lift hl using fun i : S => hs (co i)
  have hAT : A T = 0 := by
    have hrT : L.rangeRestrict T = 0 := Subtype.ext ht0
    simp [A,hrT]
  have separate (i j : S) (x : J) (h : t • A x = co i - co j) : i = j := by
    funext k
    apply residue_distinct hr (by omega)
    exact ⟨A x k,(congrFun h k).symm⟩
  let f : S → Classes p K := ev ∘ lift
  have hinj : Function.Injective f := by
    intro i j he
    obtain ⟨x,hx⟩ := desc _ _ he
    apply separate i j x
    rw [← map_smul,hx,map_sub,hl,hl]
  have hns : ¬ Function.Surjective f := by
    intro H
    obtain ⟨i,hi⟩ := H (ev (T + lift 0))
    obtain ⟨x,hx⟩ := desc _ _ hi.symm
    have hz : (0:S) = i := by
      apply separate _ _ x
      rw [← map_smul,hx,map_sub,map_add,hAT,zero_add,hl,hl]
    subst i
    exact hT x (by simpa using hx)
  obtain ⟨hf,bound⟩ := unit_classes p (by omega) K
  let : Fintype (Classes p K) := Fintype.ofFinite _
  have lt := Fintype.card_lt_of_injective_not_surjective f hinj hns
  rw [← Nat.card_eq_fintype_card (α := Classes p K)] at lt
  have H : p^n < p^((p-1)/2) := by simpa [S,Fintype.card_fun] using lt.trans_le bound
  exact lt_of_not_ge fun hn => H.not_ge (Nat.pow_le_pow_right (by omega) hn)

/-- The extension of scalars for the span of the twisted rows. -/
theorem descent_span (hp : p = 5 ∨ p = 7) {ζ : K} (hr : IsPrimitiveRoot ζ p)
    {F : Type*} [Field F] [Algebra (𝓞 K) F] [FaithfulSMul (𝓞 K) F]
    {J : Type*} [AddCommGroup J] [Module (𝓞 K) J] [Module.Finite (𝓞 K) J]
    {g : ℕ} [IsTorsionFree (𝓞 K) (Fin g → F)]
    (L : J →ₗ[𝓞 K] (Fin g → F))
    (D : J) (hd : D ≠ 0) (hD : (hr.toInteger-1) • D = 0)
    (ev : J → Classes p K)
    (desc : ∀ a b, ev a = ev b → ∃ x : J, (hr.toInteger-1) • x = a-b) :
    finrank F (Submodule.span F (L.range : Set (Fin g → F))) < (p-1)/2 :=
  (Submodule.finrank_span_le_finrank L.range (Module.Finite.iff_fg.mp (Module.Finite.range L))).trans_lt
    (descent_rank hp hr L D hd hD ev desc)

end
end StrongFermat
#print axioms StrongFermat.descent_rank
#print axioms StrongFermat.descent_span
