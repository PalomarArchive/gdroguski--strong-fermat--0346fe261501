module

public import Depth
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

@[expose] public section
open NumberField
open scoped NumberField
namespace StrongFermat
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime]

/-- Normalize a unit with rational residue a by raising it to p-1.
This preserves the exact order of the first nonconstant term below p-1. -/
theorem normalize_unit {t b : R} {n a : ℕ} (ht : Prime t)
    (ram : Associated (t^(p-1)) (p:R)) (hb : IsUnit b) (ha : Nat.Coprime a p)
    (hn : 0 < n) (hlt : n < p-1)
    (hd : t^n ∣ b-a) (he : ¬ t^(n+1) ∣ b-a) : AtDepth t (b^(p-1)) n := by
  have hp : p.Prime := Fact.out
  have hnot : ¬t ∣ ((p-1:ℕ) : R) := by
    have hc : Nat.Coprime (p-1) p := (Nat.coprime_self_sub_left hp.pos).mpr (Nat.coprime_one_left p)
    have hc' : IsCoprime ((p-1 : ℕ) : R) (p : R) := by
      simpa using (hc.isCoprime.intCast (R := R))
    intro h
    exact ht.not_isUnit (hc'.isUnit_of_dvd' h
      ((dvd_pow_self _ (by omega : p-1 ≠ 0)).trans ram.dvd))
  have hv := emultiplicity_pow_sub_pow_of_prime ht
    ((dvd_pow_self t hn.ne').trans hd) (fun d => ht.not_isUnit (isUnit_of_dvd_unit d hb)) hnot
  have hfer : (p:R) ∣ (a:R)^(p-1) - 1 := by
    have hc : IsCoprime (a:ℤ) (p:ℤ) := ha.isCoprime
    simpa using map_dvd (Int.castRingHom R) (Int.prime_dvd_pow_sub_one hp hc)
  have heq (k : ℕ) (hk : k ≤ p-1) : t^k ∣ b^(p-1)-1 ↔ t^k ∣ b-a := by
    have hh := (pow_dvd_pow t hk).trans (ram.dvd.trans hfer)
    rw [← sub_sub_sub_cancel_right (b^(p-1)) 1 ((a:R)^(p-1))]
    have hh' : t^k ∣ 1 - (a:R)^(p-1) := by simpa using hh.neg_right
    rw [dvd_sub_left hh',pow_dvd_iff_le_emultiplicity,hv,← pow_dvd_iff_le_emultiplicity]
  exact ⟨(heq n hlt.le).mpr hd, mt (heq (n+1) hlt).mp he⟩

private theorem unit_cancel_factor {t u : R} (ht : t ≠ 0) (h : Associated t (t*u)) :
    IsUnit u := by
  apply isUnit_of_dvd_one
  exact (mul_dvd_mul_iff_left ht).mp (by simpa using h.symm.dvd)

theorem cyclo_units {r : R} (hr : IsPrimitiveRoot r p) (hp : 5 ≤ p) :
    IsUnit (1+r) ∧ IsUnit (1+r+r^2) := by
  have hp' : p.Prime := Fact.out
  have hc (i : ℕ) (hi : 0 < i) (hlt : i < p) : Nat.Coprime i p :=
    (hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hlt)).symm
  have hn := sub_ne_zero.mpr (hr.ne_one hp'.one_lt)
  constructor
  · apply unit_cancel_factor hn
    rw [show (r-1)*(1+r) = r^2-1 by ring]
    exact hr.associated_sub_one_pow_sub_one_of_coprime (hc 2 (by decide) (by omega))
  · apply unit_cancel_factor hn
    rw [show (r-1)*(1+r+r^2) = r^3-1 by ring]
    exact hr.associated_sub_one_pow_sub_one_of_coprime (hc 3 (by decide) (by omega))

omit [IsDomain R] in
def realMask (b : R) (j l : ℕ) := b^j * (b*(b-1))^l

theorem unit_shape {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp : p = 5 ∨ p = 7)
    {ζ : K} (hz : IsPrimitiveRoot ζ p) :
    (∀ u : (𝓞 K)ˣ, (p:𝓞 K) ∣ (u:𝓞 K)-1 → ∃ w : (𝓞 K)ˣ, w^p = u) ∧
    (∀ u : (𝓞 K)ˣ, ∃ i j l : ℕ, ∃ w : 𝓞 K,
      (u : 𝓞 K) = hz.toInteger^i * realMask ((1+hz.toInteger)^2 * hz.toInteger^(p-1)) j l * w^p) := by
  let r := hz.toInteger
  let t := r-1
  have ht : Prime t := hz.zeta_sub_one_prime'
  have ram : Associated (t^(p-1)) (p:𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz
  have hr : IsPrimitiveRoot r p := hz.toInteger_isPrimitiveRoot
  have ur := hr.isUnit (by omega)
  let w := r^(p-1)
  have uw : IsUnit w := ur.pow _
  have wr : w*r = 1 := by
    unfold w
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hr.pow_eq_one]
  let b := (1+r)^2*w
  let c := b*(b-1)
  obtain ⟨u2,u3⟩ := cyclo_units hr (by omega)
  have ub : IsUnit b := (u2.pow 2).mul uw
  have uc : IsUnit c := by
    apply ub.mul
    rw [show b-1 = (1+r+r^2)*w by unfold b; linear_combination wr]
    exact u3.mul uw
  have b4 : b-4 = t^2*w := by
    unfold b t
    linear_combination 4*wr
  have deep (d : ℕ) (z : 𝓞 K) (uz : IsUnit z) : ¬ t^(d+1) ∣ t^d*z := by
    rw [uz.dvd_mul_right,pow_dvd_pow_iff ht.ne_zero ht.not_isUnit]
    omega
  have hb : AtDepth t (b^(p-1)) 2 := by
    apply normalize_unit (a := 4) ht ram ub (by rcases hp with rfl|rfl <;> decide)
      (by decide) (by omega)
    · rw [Nat.cast_ofNat, b4]; exact dvd_mul_right _ _
    · rw [Nat.cast_ofNat, b4]; exact deep 2 w uw
  have hc (h7 : p = 7) : AtDepth t (c^(p-1)) 4 := by
    have c12 : c-12 = t^4*w^2 + 7*(b-4) := by
      rw [show t^4*w^2 = (t^2*w)^2 by ring, ← b4]
      unfold c
      ring
    have h7d : t^5 ∣ (7:𝓞 K)*(b-4) := by
      have hh := (pow_dvd_pow t (show 5 ≤ p-1 by omega)).trans ram.dvd
      rw [h7, Nat.cast_ofNat] at hh
      exact hh.mul_right _
    apply normalize_unit (a := 12) ht ram uc (by rw [h7]; decide) (by decide) (by omega)
    · rw [Nat.cast_ofNat,c12]
      exact dvd_add (dvd_mul_right _ _) ((pow_dvd_pow t (by decide : 4 ≤ 5)).trans h7d)
    · rw [Nat.cast_ofNat,c12,dvd_add_left h7d]
      exact deep 4 _ (uw.pow 2)
  have ha : AtDepth t (ur.unit:𝓞 K) 1 := by
    change t^1 ∣ t ∧ ¬t^2 ∣ t
    rw [pow_one]
    exact ⟨dvd_rfl,fun hd => (deep 1 1 isUnit_one) (by simpa using hd)⟩
  have H := depth_criterion hp ht ram ur.unit (ub.pow (p-1)).unit (uc.pow (p-1)).unit ha hb hc
  refine ⟨H.1,fun u => ?_⟩
  obtain ⟨i,j,l,v,hv⟩ := H.2 u
  refine ⟨i,(p-1)*j,(p-1)*l,v,?_⟩
  rw [hv]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, realMask, pow_mul]
  rfl

theorem kummer_one {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp : p = 5 ∨ p = 7)
    (u : (𝓞 K)ˣ) (hu : (p:𝓞 K) ∣ (u:𝓞 K)-1) :
    ∃ w : (𝓞 K)ˣ, w^p = u :=
  (unit_shape hp (IsCyclotomicExtension.zeta_spec p ℚ K)).1 u hu

end
end StrongFermat
#print axioms StrongFermat.kummer_one
