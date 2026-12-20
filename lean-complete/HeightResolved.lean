module

public import VerifiedSpectral
public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import NormTransfer

@[expose] public section

/-!
The large-prime endpoints use the actual proof of the spectral theorem.
The all-prime assembly states the remaining obligations explicitly.
-/
open NumberField
open scoped NumberField

namespace StrongFermat

theorem verifiedHeight : HeightInput :=
  StrongFermatBridge.heightFromSpectral OAI.NumberTheory.Beal.Spectral.inequality

theorem polynomial_ge_eleven
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  norm_ge_eleven verifiedHeight hp hp11 cop eq

theorem ideal_ge_eleven {p : ℕ} [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K)) (cop : u.natAbs.Coprime v.natAbs)
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    (e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
    (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
    (e = 1 ∧ u = -v ∧ u.natAbs = 1) := by
  obtain ⟨z, hz⟩ := ideal_to_polynomial ζ hζ (by omega) I h
  exact (polynomial_ge_eleven hp.out hp11 cop hz).2

theorem multiplicity_bound {x y : ℤ} {n : ℕ} (hn : 11 ≤ n) (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (hcp : x.natAbs.Coprime y.natAbs) :
    (98/625 : ℝ) * n * Real.log x.natAbs ≤
      Real.log (lowFive (x^n-y^n).natAbs) + (8/5:ℝ) * Real.log 2 + 3.4332 :=
  power_difference verifiedHeight hn hy hlt hcp

theorem all_of_five_seven (five : SmallCase 5) (seven : SmallCase 7)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  norm_form verifiedHeight five seven hp hp5 cop eq

end StrongFermat

#print axioms StrongFermat.verifiedHeight
#print axioms StrongFermat.polynomial_ge_eleven
#print axioms StrongFermat.ideal_ge_eleven
#print axioms StrongFermat.multiplicity_bound
#print axioms StrongFermat.all_of_five_seven
