module

public import FifthReduction
public import FifthEvalPlain
public import FifthEvalPlus
public import FifthEvalMinus

@[expose] public section

/-!
The three closed Boolean equalities are proved by kernel reduction.
For the implication from those equalities, see FifthReduction.lean.
Each prime and the full interval of indices are checked in Lean.
-/
open scoped NumberField
namespace StrongFermat
open Certificate

theorem certificate_results : CertificateResults :=
  ⟨validPlain,validPlus,validMinus⟩

theorem five : SmallCase 5 := five_of_results certificate_results

theorem polynomial
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  polynomial_of_results certificate_results hp hp5 cop eq

theorem ideal {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K)) (cop : u.natAbs.Coprime v.natAbs)
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    (e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
    (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
    (e = 1 ∧ u = -v ∧ u.natAbs = 1) :=
  ideal_of_results certificate_results hp5 ζ hζ I cop h

end StrongFermat
#print axioms StrongFermat.five
#print axioms StrongFermat.polynomial
#print axioms StrongFermat.ideal
