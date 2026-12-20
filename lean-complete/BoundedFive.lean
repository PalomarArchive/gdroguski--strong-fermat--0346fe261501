module

public import Seven
public import FiveUpper

@[expose] public section

namespace StrongFermat

/-- Bounded statement still to check at exponent five. -/
def ResidualFive : Prop := ∀ D : Five.Data, D.x.natAbs < 2^123 → False

theorem bounded_five (D : Five.Data) : D.x.natAbs < 2^123 :=
  Five.five_upper OAI.NumberTheory.Beal.Spectral.inequality D

theorem five_of_bounded (H : ResidualFive) : SmallCase 5 := by
  intro x y z e he hy hlt hc h
  have hg : (∑ i ∈ Finset.range 5, x^i * y^(5-1-i)) = (5 : ℤ)^e * z^5 := by
    apply mul_right_cancel₀ (show x-y ≠ 0 by omega)
    rw [geom_sum₂_mul,h]; ring
  let D : Five.Data := ⟨x,y,z,e,he,hy,hlt,hc,hg⟩
  exact H D (bounded_five D)

theorem all_of_bounded_five (H : ResidualFive)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (cop : u.natAbs.Coprime v.natAbs)
    (eq : (∑ i ∈ Finset.range p, u^i * (-v)^(p-1-i)) = (p:ℤ)^e * z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  all_of_five_seven (five_of_bounded H) seven hp hp5 cop eq

end StrongFermat
#print axioms StrongFermat.bounded_five
#print axioms StrongFermat.all_of_bounded_five
