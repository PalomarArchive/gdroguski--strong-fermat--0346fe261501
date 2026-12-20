module

public import PowerLift

@[expose] public section
open NumberField
open scoped NumberField
namespace StrongFermat
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

/-- Every embedding sending one primitive root to another acts on the integers. -/
theorem move_root {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {s : 𝓞 K} (hs : IsPrimitiveRoot s p) :
    ∃ f : 𝓞 K →+* 𝓞 K, f hζ.toInteger = s := by
  have hp : p.Prime := Fact.out
  let e := hζ.embeddingsEquivPrimitiveRoots K (Polynomial.cyclotomic.irreducible_rat hp.pos)
  let v : ↥(primitiveRoots p K) :=
    ⟨s,(mem_primitiveRoots hp.pos).mpr (hs.map_of_injective RingOfIntegers.coe_injective)⟩
  let σ := e.symm v
  refine ⟨RingOfIntegers.mapRingHom σ.toRingHom, RingOfIntegers.ext ?_⟩
  have he : e σ = v := e.apply_symm_apply _
  have hev := congrArg Subtype.val he
  change σ ζ = (s:K)
  simpa [e,v] using hev

variable {R : Type*} [CommRing R]

/-- The factor left after choosing a unit class behaves symmetrically
under inversion, except for one integral power of the argument. -/
def shape (p i j l : ℕ) (a r : R) :=
  r^i * realMask ((1+r)^2 * r^(p-1)) j l * a

theorem rev_mask {r s : R} (hrs : r*s=1) (hr : r^p = 1) (hs : s^p = 1)
    (j l : ℕ) :
    realMask ((1+r)^2 * r^(p-1)) j l = realMask ((1+s)^2 * s^(p-1)) j l := by
  have hp : p.Prime := Fact.out
  have hr' : r^(p-1) = s := by
    calc
      _ = r^(p-1)*(r*s) := by rw [hrs,mul_one]
      _ = s := by rw [← mul_assoc,pow_sub_one_mul hp.ne_zero,hr,one_mul]
  have hs' : s^(p-1) = r := by
    calc
      _ = s^(p-1)*(r*s) := by rw [hrs,mul_one]
      _ = r := by rw [mul_comm r s, ← mul_assoc,pow_sub_one_mul hp.ne_zero,hs,one_mul]
  rw [hr',hs',show (1+r)^2*s = (1+s)^2*r by linear_combination (r-s)*hrs]

theorem shape_cross {r s : R} (hrs : r*s=1) (hr : r^p = 1) (hs : s^p = 1)
    (i j l : ℕ) (a : R) :
    (shape p i j l a r)^2 * shape p i j l a (s^2) =
    (shape p i j l a s)^2 * shape p i j l a (r^2) := by
  have h₁ := rev_mask hrs hr hs j l
  have h₂ := rev_mask (r := r^2) (s := s^2) (by rw [← mul_pow,hrs,one_pow])
    (p := p) (by rw [pow_right_comm,hr,one_pow]) (by rw [pow_right_comm,hs,one_pow]) j l
  unfold shape
  rw [h₁,h₂, pow_right_comm r 2 i, pow_right_comm s 2 i]
  ring


/-- Four actual conjugate factors. Their reductions satisfy a single
cross-product identity in the quotient ring modulo p. -/
theorem four_factors (hp : p = 5 ∨ p = 7)
    {x y z : ℤ} {e : ℕ} (hy : y ≠ 0) (hcp : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i * y^(p-1-i)) = (p : ℤ)^e * z^p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    let r := hζ.toInteger
    let s := hζ.inv.toInteger
    ∃ A B C D : 𝓞 K, (x:𝓞 K)-y*r = (1-r)^e*A ∧ (x:𝓞 K)-y*s = (1-s)^e*B ∧
      (x:𝓞 K)-y*r^2 = (1-r^2)^e*C ∧ (x:𝓞 K)-y*s^2 = (1-s^2)^e*D ∧
      (p:𝓞 K) ∣ A^2*D-B^2*C := by
  let r := hζ.toInteger
  let s := hζ.inv.toInteger
  have hr := hζ.toInteger_isPrimitiveRoot
  have hs := hζ.inv.toInteger_isPrimitiveRoot
  have hrs : r*s = 1 := RingOfIntegers.ext (mul_inv_cancel₀ (hζ.ne_zero (by omega)))
  obtain ⟨u,w,hw⟩ := small_power_factor p hp K hy hcp h r hr
  obtain ⟨i,j,l,v,hv⟩ := (unit_shape hp hζ).2 u
  rw [hv, show w^p * (r^i * realMask ((1+r)^2*r^(p-1)) j l * v^p) =
    r^i * realMask ((1+r)^2*r^(p-1)) j l * (w*v)^p by rw [mul_pow]; ring] at hw
  obtain ⟨a,ha⟩ := pow_near_int p (w*v)
  let m := Ideal.Quotient.mk (Ideal.span {(p:𝓞 K)})
  have lift (b : 𝓞 K) (hb : IsPrimitiveRoot b p) :
      ∃ U : 𝓞 K, (x:𝓞 K)-y*b = (1-b)^e*U ∧ m U = shape p i j l (a:𝓞 K ⧸ Ideal.span {(p:𝓞 K)}) (m b) := by
    obtain ⟨f,hf⟩ := move_root hζ hb
    have H := congrArg f hw
    have H' : m (f (w*v)^p) = (a:𝓞 K ⧸ Ideal.span {(p:𝓞 K)}) := by
      have hh := map_dvd f ha
      rw [map_sub,map_pow,map_intCast,map_natCast] at hh
      rw [← map_intCast m a,Ideal.Quotient.eq,Ideal.mem_span_singleton]
      exact hh
    refine ⟨shape p i j l (f (w*v)^p) b, ?_, ?_⟩
    · simpa only [shape,realMask,r,map_sub,map_one,map_mul,map_add,map_pow,map_intCast,hf] using H
    · simp only [shape,realMask,map_mul,map_pow,map_sub,map_one,map_add]
      simp only [map_pow, map_mul] at H'
      rw [H']
  have h2 : Nat.Coprime 2 p := by rcases hp with rfl|rfl <;> decide
  obtain ⟨A,hA,hA'⟩ := lift r hr
  obtain ⟨B,hB,hB'⟩ := lift s hs
  obtain ⟨C,hC,hC'⟩ := lift (r^2) (hr.pow_of_coprime 2 h2)
  obtain ⟨D,hD,hD'⟩ := lift (s^2) (hs.pow_of_coprime 2 h2)
  refine ⟨A,B,C,D,hA,hB,hC,hD,?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change m (A^2*D) = m (B^2*C)
  rw [map_mul,map_mul,map_pow,map_pow,hA',hB',hC',hD',map_pow,map_pow]
  exact shape_cross (p := p) (by rw [← map_mul,hrs,map_one])
    (by rw [← map_pow,hr.pow_eq_one,map_one]) (by rw [← map_pow,hs.pow_eq_one,map_one]) _ _ _ _

end
end StrongFermat
#print axioms StrongFermat.four_factors
