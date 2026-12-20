module

public import SevenUpper
public import SevenLower
public import HeightResolved

@[expose] public section

/-! No small-case or height assumptions. Uses the proved spectral
inequality, the arithmetic at seven, and three split-prime certificates. -/
open scoped NumberField
namespace StrongFermat

theorem seven : SmallCase 7 := by
  intro x y z e he hy hlt hc h
  have lower := Sieve.seven_lower hy hlt hc h
  have upper := seven_upper OAI.NumberTheory.Beal.Spectral.inequality he hy hlt hc h
  exact lower.not_gt upper

theorem polynomial_ge_seven
    {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) := by
  by_cases h11 : 11 ≤ p
  · exact polynomial_ge_eleven hp h11 cop eq
  have hp' : p = 7 := by interval_cases p <;> first | rfl | (exfalso; revert hp; decide)
  subst p
  have hcop : u.natAbs.Coprime (-v).natAbs := by simpa
  have ham := ramification_le_one (by decide : Nat.Prime 7) (by decide) hcop eq
  by_cases hzero : u=0 ∨ -v=0
  · have hsmall : u.natAbs + v.natAbs = 1 := by
      rcases hzero with hh|hh
      · subst u; simpa using cop
      · rw [neg_eq_zero] at hh
        subst v; simpa using cop
    have hex : (7:ℤ)^e*z^7 = 1 := by
      rw [Nat.cast_ofNat] at eq
      rw [← eq]
      have hcases : (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1) ∨ (v=0 ∧ u=1) ∨ (v=0 ∧ u= -1) := by omega
      rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have he : e = 0 := by
      by_contra hn
      have hd : (7:ℤ) ∣ 1 := by rw [← hex]; exact dvd_mul_of_dvd_left (dvd_pow_self (7:ℤ) hn) _
      exact (by decide : ¬ (7:ℤ) ∣ 1) hd
    rw [he,pow_zero,one_mul] at hex
    exact ⟨(by decide : Odd 7).pow_inj.mp (hex.trans (one_pow _).symm), .inl ⟨he,hsmall⟩⟩
  obtain ⟨hu,hv⟩ := not_or.mp hzero
  obtain ⟨he,ha,_,hz⟩ := normalize (by decide : Nat.Prime 7) (by decide) ham
    (fun x y w h₁ h₂ h₃ h₄ => seven x y w e ham h₁ h₂ h₃ h₄) hu hv hcop eq
  refine ⟨hz,Or.inr ?_⟩
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using he,ha⟩
  · exact Or.inr ⟨rfl,by simpa using he,ha⟩

theorem ideal_ge_seven {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (ζ : K) p)
    {u v : ℤ} {e : ℕ} (I : Ideal (𝓞 K)) (cop : u.natAbs.Coprime v.natAbs)
    (h : Ideal.span {(u : 𝓞 K) + (v : 𝓞 K) * ζ} = Ideal.span {1 - ζ} ^ e * I ^ p) :
    (e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
    (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
    (e = 1 ∧ u = -v ∧ u.natAbs = 1) := by
  obtain ⟨z, hz⟩ := ideal_to_polynomial ζ hζ (by omega) I h
  exact (polynomial_ge_seven hp.out hp7 cop hz).2

end StrongFermat
#print axioms StrongFermat.seven
#print axioms StrongFermat.polynomial_ge_seven
#print axioms StrongFermat.ideal_ge_seven
