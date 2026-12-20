module

public import HeightResolved
public import GeometricBridge

@[expose] public section

/-!
The unrestricted classification is conditional on constructing the two
geometric packages. The large-prime results in HeightResolved are unconditional.
-/

open NumberField
open scoped NumberField
namespace StrongFermat

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def GeometryAt (p g : ℕ) [Fact p.Prime] : Prop :=
  ∃ (K F R : Type) (_ : Field K) (_ : NumberField K) (_ : IsCyclotomicExtension {p} ℚ K)
    (_ : Field F) (_ : CommRing R) (_ : Algebra (𝓞 K) F)
    (_ : FaithfulSMul (𝓞 K) F) (_ : Module.IsTorsionFree (𝓞 K) (Fin g → F))
    (r : K) (hr : IsPrimitiveRoot r p) (H : Chart p g R F),
      GlobalJacobians hr H ∧ LocalLogarithms r H

theorem small_of_package {p g : ℕ} [Fact p.Prime]
    (hp : p = 5 ∨ p = 7) (hg : g = (p-1)/2) (G : GeometryAt p g) :
    SmallCase p := by
  obtain ⟨K,F,R,_,_,_,_,_,_,_,_,r,hr,H,hglo,hloc⟩ := G
  exact small_of_geometry hr hp hg H hglo hloc

/-- All signed pairs with the two outstanding dependencies displayed. -/
theorem classification_of_geometry (h5 : GeometryAt 5 2) (h7 : GeometryAt 7 3)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  all_of_five_seven (small_of_package (.inl rfl) rfl h5)
    (small_of_package (.inr rfl) rfl h7) hp hp5 cop eq

theorem ideal_of_geometry (h5 : GeometryAt 5 2) (h7 : GeometryAt 7 3)
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K)) (cop : u.natAbs.Coprime v.natAbs)
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    (e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
    (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
    (e = 1 ∧ u = -v ∧ u.natAbs = 1) := by
  obtain ⟨z,hz⟩ := ideal_to_polynomial ζ hζ (by omega) I h
  exact (classification_of_geometry h5 h7 hp.out hp5 cop hz).2

end StrongFermat
#print axioms StrongFermat.classification_of_geometry
#print axioms StrongFermat.ideal_of_geometry
