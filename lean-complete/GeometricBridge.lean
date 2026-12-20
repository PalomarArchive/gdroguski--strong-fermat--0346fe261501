module

public import Pairing
public import UnitEvaluation
public import CurvePoints

@[expose] public section

/-!
Precisely conditional bridge for §§5–7. The two missing constructions,
GlobalJacobians and LocalLogarithms, are propositions, never axioms.
-/

open NumberField StrongFermat.SmallResidues
open scoped NumberField nonZeroDivisors

namespace StrongFermat
noncomputable section

variable {p g : ℕ} {K : Type} [Field K] [NumberField K]
variable {F R : Type} [Field F] [CommRing R]
variable [Algebra (𝓞 K) F] [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

/-- Geometric inputs for one Jacobian. These require the actual divisor,
Weil pairing and rational point arguments from §5. -/
def GlobalJacobians {r : K} (hr : IsPrimitiveRoot r p) (H : Chart p g R F) : Prop :=
  ∀ b : Branch, ∃ (J A Γ : Type) (_ : AddCommGroup J) (_ : Module (𝓞 K) J)
    (_ : Module.Finite (𝓞 K) J) (_ : AddCommGroup A) (_ : Module (𝓞 K) A)
    (ι : J →ₗ[𝓞 K] A) (_ : Function.Injective ι) (act : Γ → A →ₗ[𝓞 K] A)
    (_ : ∀ a, (∀ σ, act σ a = a) → ∃ j, ι j = a)
    (_ : ∀ j, ∃ q, (p:𝓞 K) • q = ι j)
    (value : J → K) (_ : ∀ x, value x ≠ 0)
    (_ : ∀ x v, (p:ℤ) ∣ FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (value x)))
    (triv : A → Prop)
    (_ : ∀ x y q, (∃ z : K, value y = value x * z^p) → (p:𝓞 K) • q = ι (x-y) →
      ∀ σ, triv (act σ q - q))
    (_ : ∀ v, (p:𝓞 K) • v = 0 → triv v → ∃ w, (p:𝓞 K) • w = 0 ∧ (hr.toInteger-1) • w = v)
    (_ : ∀ x σ, act σ (ι x) = ι x)
    (D : J) (_ : D ≠ 0) (_ : (hr.toInteger-1) • D = 0)
    (L : J →+ (Fin g → F)) (_ : ∀ x, L (hr.toInteger • x) = hr.toInteger • L x),
      H.W b = Submodule.span F (Set.range L)

/-- All the arithmetic points required for a branch. -/
def AffinePoints (S : Seed p K) (g : ℕ) (r : K) : Prop :=
  ∀ j : ℕ, j < g →
    let T := ind S.branch j r
    let k := ratioK S.branch r
    let a := U S.branch (S.x:K) S.y T.1
    let b := U S.branch (S.x:K) S.y T.2.1
    let c := U S.branch (S.x:K) S.y T.2.2
    k ≠ 0 ∧ k ≠ 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧
    b-c = k*(a-c) ∧ OnCurve p g k (1/k) ((1+1/k)/(2*k^g)) ∧
    (a/c+b/c/k)/(2*k^g) ≠ (1+1/k)/(2*k^g) ∧
    ∃ d : K, d^p = (a/c)*(b/c) ∧ OnCurve p g k (d/k) ((a/c+b/c/k)/(2*k^g))

/-- The remaining local obligation uses the constructed points and
normalized inputs, with no hypothesis of an integer solution. -/
def LocalLogarithms (r : K) (H : Chart p g R F) : Prop :=
  ∀ S : Seed p K, AffinePoints S g r →
    ∃ (c d t : R) (v : Fin g → R) (E : Matrix (Fin g) (Fin g) R)
      (A C : Matrix (Fin g) (Fin g) F),
    d ≠ 0 ∧ H.red t = 0 ∧ (∀ j, H.red (v j) = node S.branch (j.val + 1 : ZMod p)) ∧
    (∀ i, A.row i ∈ H.W S.branch) ∧ A * C = H.inc.mapMatrix (approximate c d t v E)

variable [FaithfulSMul (𝓞 K) F] [Module.IsTorsionFree (𝓞 K) (Fin g → F)]

theorem rank_of_global {r : K} (hr : IsPrimitiveRoot r p) (hp : p = 5 ∨ p = 7)
    (hg : g = (p-1)/2) (H : Chart p g R F) (G : GlobalJacobians hr H) : RankUpper H := by
  intro b
  obtain ⟨J,A,Γ,_,_,_,_,_,ι,hinj,act,fixed,divide,value,nonzero,counts,triv,recip,orth,rat,D,hD,ht,L,rot,hW⟩ := G b
  obtain ⟨ev,hev⟩ := evaluation_classes hp value nonzero counts
  let L' : J →ₗ[𝓞 K] (Fin g → F) := { L with map_smul' := rotation_linear hr L rot }
  have le : H.W b = Submodule.span F (L'.range : Set (Fin g → F)) := hW
  rw [le]
  exact (descent_span hp hr L' D hD ht ev
    (descend_by_pairing hr ι hinj act fixed divide ev triv (fun x y q h => recip x y q (hev x y h)) orth rat)).trans_eq hg.symm

omit [Algebra (𝓞 K) F] [FaithfulSMul (𝓞 K) F] [Module.IsTorsionFree (𝓞 K) (Fin g → F)] in
theorem rows_of_local {r : K} (hr : IsPrimitiveRoot r p) (hp : p = 5 ∨ p = 7)
    (hg : g = (p-1)/2) (H : Chart p g R F) (G : LocalLogarithms r H) : LocalRows H := by
  intro x y z e _ hy hlt hcp h
  obtain ⟨S⟩ := seed_of_input p hp K hy hlt hcp h
  have pts : AffinePoints S g r := fun j hj =>
    curve_from_seed S Fact.out (by omega) (by omega) hr j (by omega)
  exact ⟨S.branch,G S pts⟩

theorem small_of_geometry {r : K} (hr : IsPrimitiveRoot r p) (hp : p = 5 ∨ p = 7)
    (hg : g = (p-1)/2) (H : Chart p g R F) (G : GlobalJacobians hr H)
    (L : LocalLogarithms r H) : SmallCase p :=
  small_of_rows H (by omega) (rank_of_global hr hp hg H G) (rows_of_local hr hp hg H L)

end
end StrongFermat
#print axioms StrongFermat.small_of_geometry
