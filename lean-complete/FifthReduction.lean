module

public import FifthClosure
public import FifthDataPlain
public import FifthDataPlus
public import FifthDataMinus

@[expose] public section
open scoped NumberField
namespace StrongFermat
open Certificate

/-- Exact, closed computational inputs to the kernel-checked reduction. -/
def CertificateResults : Prop :=
  dataPlain.valid 0 (2^123) = true ∧
  dataPlus.valid 1 (2^124) = true ∧
  dataMinus.valid (-1) (2^124) = true

theorem five_of_results (h : CertificateResults) : SmallCase 5 :=
  five_of_bounded (residual_of_certificates h.1 h.2.1 h.2.2)

theorem polynomial_of_results (h : CertificateResults)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  all_of_five_seven (five_of_results h) seven hp hp5 cop eq

theorem ideal_of_results (res : CertificateResults) {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K)) (cop : u.natAbs.Coprime v.natAbs)
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    (e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
    (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
    (e = 1 ∧ u = -v ∧ u.natAbs = 1) := by
  obtain ⟨z, hz⟩ := ideal_to_polynomial ζ hζ (by omega) I h
  exact (polynomial_of_results res hp.out hp5 cop hz).2

end StrongFermat
#print axioms StrongFermat.five_of_results
#print axioms StrongFermat.polynomial_of_results
#print axioms StrongFermat.ideal_of_results
