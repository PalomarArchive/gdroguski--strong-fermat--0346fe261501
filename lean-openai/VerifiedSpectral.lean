module

public import FermatBridge

/-! Conditional endpoints. The exact upstream spectral proposition is an argument. -/
@[expose] public section
noncomputable section
namespace StrongFermatBridge
open OAI.NumberTheory.Beal StrongFermat Real

theorem norm_ge_eleven_of_spectral (H : Spectral.SpectralInequality) 
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {u v z : ℤ} {e : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (h : (∑ i ∈ Finset.range p, u^i*(-v)^(p-1-i)) = (p:ℤ)^e*z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  StrongFermat.norm_ge_eleven (heightFromSpectral H) hp hp11 huv h

theorem norm_form_of_spectral (H : Spectral.SpectralInequality) (five : SmallCase 5) (seven : SmallCase 7)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (h : (∑ i ∈ Finset.range p, u^i*(-v)^(p-1-i)) = (p:ℤ)^e*z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  StrongFermat.norm_form (heightFromSpectral H) five seven hp hp5 huv h

theorem power_difference_of_spectral (H : Spectral.SpectralInequality)
    {x y : ℤ} {n : ℕ} (hn : 11 ≤ n) (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (hcp : x.natAbs.Coprime y.natAbs) :
    (98/625 : ℝ) * n * log x.natAbs ≤
      log (lowFive (x^n-y^n).natAbs) + (8/5:ℝ) * log 2 + 3.4332 :=
  StrongFermat.power_difference (heightFromSpectral H) hn hy hlt hcp

end StrongFermatBridge
end
#print axioms StrongFermatBridge.norm_ge_eleven_of_spectral
#print axioms StrongFermatBridge.norm_form_of_spectral
#print axioms StrongFermatBridge.power_difference_of_spectral
