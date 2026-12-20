module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Positivity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# Strong Fermat for diagonal prime exponents
Formal reduction. Theorem norm_form takes a height inequality and the cases
5 and 7. Theorem norm_from_rows instead takes the height inequality together
with upper-rank and local approximation inputs at each of those two primes.
All finite certificates are proved inside Lean.
-/
@[expose] public section

/-!
# Arithmetic reduction to a bound for a difference of powers

Throughout, x and y are signed integers, |y| < |x| and y ≠ 0.
The analytic input is isolated in the inequality hE of no_large.
-/

namespace StrongFermat

/-- Product of primes greater than 3 occurring with multiplicity 1, 2 or 3. -/
def lowPart (d : ℕ) : ℕ :=
  ∏ q ∈ d.primeFactors.filter (fun q => 3 < q ∧ d.factorization q ≤ 3), q

private theorem prime_dvd_sub {x y : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ x ^ p - y ^ p) : (p : ℤ) ∣ x - y := by
  have H := dvd_sub (dvd_add h (Int.prime_dvd_pow_self_sub hp y))
    (Int.prime_dvd_pow_self_sub hp x)
  ring_nf at H ⊢
  exact H

/-- A prime whose multiplicity is strictly below p comes from the linear factor. -/
theorem low_prime_dvd_lt {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {x y z : ℤ} {e : ℕ}
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) (hq : q.Prime)
    (hd : q ∣ (x^p-y^p).natAbs)
    (hle : (x^p-y^p).natAbs.factorization q < p) : q ∣ (x-y).natAbs := by
  by_cases hn : (x^p-y^p).natAbs = 0
  · have hh : x = y := (hp.odd_of_ne_two (by omega)).pow_inj.mp
      (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn))
    simp [hh]
  have hdiv : (q : ℤ) ∣ x-y := by
    have H := Int.natCast_dvd.mpr hd
    by_cases hqp : q = p
    · subst q; exact prime_dvd_sub hp H
    rw [h] at H
    have hprime := Nat.prime_iff_prime_int.mp hq
    rcases hprime.dvd_or_dvd H with hL | hZ
    · rcases hprime.dvd_or_dvd hL with hxy | he
      · exact hxy
      · have : q ∣ p := Int.natCast_dvd_natCast.mp (hprime.dvd_of_dvd_pow he)
        exact False.elim (hqp ((Nat.dvd_prime hp).mp this |>.resolve_left hq.ne_one))
    · have hpz := pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hZ) p
      have hh : q ^ p ∣ (x^p-y^p).natAbs := by
        apply Int.natCast_dvd.mp
        rw [Int.natCast_pow,h]
        exact dvd_mul_of_dvd_right hpz _
      have ht := (hq.pow_dvd_iff_le_factorization hn).mp hh
      omega
  exact Int.natCast_dvd.mp hdiv

theorem low_prime_dvd {p q : ℕ} (hp : p.Prime) (hp6 : 6 ≤ p) {x y z : ℤ} {e : ℕ}
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) (hq : q.Prime) (hd : q ∣ (x^p-y^p).natAbs)
    (hlt : (x^p-y^p).natAbs.factorization q < 6) : q ∣ (x-y).natAbs :=
  low_prime_dvd_lt hp (by omega) h hq hd (by omega)

/-- Every small-multiplicity prime must come from the linear factor. -/
theorem lowPart_dvd {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    {x y z : ℤ} {e : ℕ}
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) :
    lowPart (x^p-y^p).natAbs ∣ (x-y).natAbs := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  obtain ⟨hmem,_,hle⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpq, hd, hn⟩ := Nat.mem_primeFactors.mp hmem
  have hdiv := low_prime_dvd_lt hp (by omega) h hpq hd (by omega)
  have hne : x-y ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at hn
    simp at hn
  exact Nat.mem_primeFactors.mpr ⟨hpq,hdiv,Int.natAbs_ne_zero.mpr hne⟩

private theorem large_power {a p : ℕ} (ha : 2 ≤ a) (hp : 11 ≤ p) :
    2*p < a^(p-2) := by
  have ht := Nat.lt_two_pow_self (n := p-4)
  calc
    2*p < 4*((p-4)+1) := by omega
    _ ≤ 4*2^(p-4) := by omega
    _ = 2^(p-2) := by rw [show p-2 = 2+(p-4) by omega, pow_add]; norm_num
    _ ≤ a^(p-2) := Nat.pow_le_pow_left ha _

private theorem gap_lower {a b p : ℕ} (ha : 2 ≤ a) (hab : b < a) (hp : 11 ≤ p) :
    b^p + (a+b)*p < a^p := by
  have hl := large_power ha hp
  have hb : b^p ≤ b * a^(p-1) := by
    calc
      _ = b * b^(p-1) := by rw [show p=(p-1)+1 by omega] ; simp [pow_succ']
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le _)
  have hc : (a+b)*p < a^(p-1) := by
    calc
      _ ≤ (2*a)*p := Nat.mul_le_mul_right _ (by omega)
      _ = a*(2*p) := by ring
      _ < a*a^(p-2) := Nat.mul_lt_mul_of_pos_left hl (by omega)
      _ = _ := by rw [show p-1 = p-2+1 by omega, pow_succ']
  calc
    _ < b * a^(p-1) + a^(p-1) := Nat.add_lt_add_of_le_of_lt hb hc
    _ = (b+1)*a^(p-1) := by ring
    _ ≤ a*a^(p-1) := Nat.mul_le_mul_right _ hab
    _ = a^p := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]

/-- A nontrivial solution has |z| greater than one. -/
theorem z_large {p : ℕ} (hp11 : 11 ≤ p) {x y z : ℤ} {e : ℕ}
    (he : e ≤ 1) (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) : 1 < z.natAbs := by
  by_contra! hz
  have ha := Int.natAbs_pos.mpr hy
  have hl := gap_lower (show 2 ≤ x.natAbs by omega) hlt hp11
  have hd : (x^p-y^p).natAbs ≤ (x.natAbs+y.natAbs)*p := by
    rw [h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast]
    have h1 : p^e ≤ p := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) he
    have h2 : z.natAbs ^ p ≤ 1 := by simpa using Nat.pow_le_pow_left hz p
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Int.natAbs_sub_le x y) h1) h2).trans (by simp)
  have hh := Int.natAbs_add_le (x^p-y^p) (y^p)
  rw [sub_add_cancel, Int.natAbs_pow, Int.natAbs_pow] at hh
  omega


/-- Each prime dividing the powered factor lies in the progression 1 mod p.
At q=p use exact multiplicity one, including when e=0. -/
theorem prime_of_powered_factor {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) {x y z : ℤ} {e : ℕ} (hqz : q ∣ z.natAbs)
    (hxy : x.natAbs.Coprime y.natAbs) (hne : x-y ≠ 0)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) :
    p ∣ q-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have qz := Int.natCast_dvd.mpr hqz
  have hq' := Nat.prime_iff_prime_int.mp hq
  have hdiv : (q : ℤ) ∣ x ^ p - y ^ p := by
    rw [h]; exact dvd_mul_of_dvd_right (qz.trans (dvd_pow_self _ hp.ne_zero)) _
  have hx : ¬ (q : ℤ) ∣ x := by
    intro hqx
    have hqy := hq'.dvd_of_dvd_pow ((dvd_iff_dvd_of_dvd_sub hdiv).mp
      (hqx.trans (dvd_pow_self _ hp.ne_zero)))
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      (Int.natCast_dvd.mp hqx) (Int.natCast_dvd.mp hqy) hxy
  have hy : ¬ (q : ℤ) ∣ y := by
    intro hqy
    exact hx <| hq'.dvd_of_dvd_pow <| (dvd_iff_dvd_of_dvd_sub hdiv).mpr
      (hqy.trans (dvd_pow_self _ hp.ne_zero))
  have hg : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) = (p:ℤ)^e*z^p := by
    apply mul_right_cancel₀ hne
    rw [geom_sum₂_mul,h]
    ring
  have hdiff : ¬ (q : ℤ) ∣ x-y := by
    intro hqxy
    by_cases hqp : q = p
    · subst q
      have hh := emultiplicity_geom_sum₂_eq_one hq' (hp.odd_of_ne_two (by omega)) hqxy hx
      rw [hg] at hh
      have hbad := ((emultiplicity_eq_coe (n := 1) (a := (p:ℤ))
        (b := (p:ℤ)^e*z^p)).mp (by rw [Nat.cast_one]; exact hh)).2
      apply hbad
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (show 1+1 ≤ p by omega)).trans
        (pow_dvd_pow_of_dvd qz p)) _
    · have hnot : ¬ (q : ℤ) ∣ (p:ℤ) := fun hqp' =>
        hqp (((Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp hqp')).resolve_left hq.ne_one)
      apply not_dvd_geom_sum₂ hq' hqxy hx hnot
      rw [hg]
      exact dvd_mul_of_dvd_right (qz.trans (dvd_pow_self _ hp.ne_zero)) _
  have hu : (x : ZMod q) ^ p = (y : ZMod q) ^ p := by
    rw [← Int.cast_pow, ← Int.cast_pow]
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mpr hdiv).symm
  have hxin : (x : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  have hyin : (y : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  have hwp : ((x:ZMod q) / y)^p = 1 := by rw [div_pow,hu, div_self (pow_ne_zero _ hyin)]
  have hw : (x:ZMod q) / y ≠ 1 := fun hh =>
    hdiff ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      ((div_eq_one_iff_eq hyin).mp hh).symm)
  rw [← orderOf_eq_prime hwp hw]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero hxin hyin))

/-- The arithmetic excludes the small base range before any height input. -/
theorem base_prime {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) {x y z : ℤ} {e : ℕ}
    (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) : 2*p+1 ≤ x.natAbs := by
  have hz := z_large hp11 he hy hlt h
  have hne : x-y ≠ 0 := by
    intro h0
    exact hlt.ne (congrArg Int.natAbs (sub_eq_zero.mp h0).symm)
  obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd hz.ne'
  obtain ⟨k,hk⟩ := prime_of_powered_factor hp (by omega) hq hqz hxy hne h
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    have hq1 := hq.one_lt
    rcases (show k=0 ∨ k=1 by omega) with hk0|hk1
    · rw [hk0,mul_zero] at hk; omega
    · rw [hk1,mul_one] at hk
      obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
      omega
  have hqbound : 2*p + 1 ≤ q := by
    have := Nat.mul_le_mul_left p hk2
    omega
  have hzb := hqbound.trans (Nat.le_of_dvd (by omega) hqz)
  have h₁ : (x-y).natAbs * z.natAbs^p ≤ (x^p-y^p).natAbs := by
    rw [h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have h₂ : (x^p-y^p).natAbs ≤ (x-y).natAbs * x.natAbs^p := by
    have hpow := Nat.pow_le_pow_left hlt.le p
    have hltx : 0 < (x-y).natAbs := Int.natAbs_pos.mpr hne
    by_cases htwo : 2 ≤ (x-y).natAbs
    · have htri := Int.natAbs_sub_le (x^p) (y^p)
      rw [Int.natAbs_pow,Int.natAbs_pow] at htri
      exact le_trans (by omega : _ ≤ 2*x.natAbs^p) (Nat.mul_le_mul_right _ htwo)
    apply le_trans _ (Nat.le_mul_of_pos_left _ hltx)
    rw [← Int.natAbs_pow] at hpow ⊢
    rw [← Int.natAbs_pow] at hpow
    rcases (show 0 ≤ x ∧ 0 ≤ y ∨ x ≤ 0 ∧ y ≤ 0 by omega) with ⟨hx,hy'⟩|⟨hx,hy'⟩
    · have hx' := pow_nonneg hx p
      have hy'' := pow_nonneg hy' p
      omega
    · have hx' := (hp.odd_of_ne_two (by omega)).pow_nonpos hx
      have hy'' := (hp.odd_of_ne_two (by omega)).pow_nonpos hy'
      omega
  have h₃ := Nat.le_of_mul_le_mul_left (h₁.trans h₂) (Int.natAbs_pos.mpr hne)
  exact hzb.trans (le_of_not_gt fun hh => (Nat.pow_lt_pow_left hh hp.ne_zero).not_ge h₃)

theorem base_large {p : ℕ} (hp : p.Prime) (hp37 : 37 ≤ p) {x y z : ℤ} {e : ℕ}
    (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) : 51 ≤ x.natAbs := by
  have := base_prime hp (by omega) he hxy hy hlt h
  omega

/-- Strong Fermat for p ≥ 37, given the low-order prime product bound.
The height premise is explicit. No hypothesis about the class group or a
factorization of z is required. -/
theorem no_large {p : ℕ} (hp : p.Prime) (hp37 : 37 ≤ p) {x y z : ℤ} {e : ℕ}
    (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (hE : 51 ≤ x.natAbs → x.natAbs^4 < 65536 * lowPart ((x^p-y^p).natAbs))
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) : False := by
  have h51 := base_large hp hp37 he hxy hy hlt h
  have hn : 0 < (x-y).natAbs :=
    Int.natAbs_pos.mpr <| fun heq => hlt.ne (congrArg Int.natAbs (sub_eq_zero.mp heq).symm)
  have hbound := (Nat.le_of_dvd hn (lowPart_dvd hp (by omega) h)).trans
    (Int.natAbs_sub_le x y)
  have hc : 2*65536 < x.natAbs^3 := by
    have := Nat.pow_le_pow_left h51 3
    norm_num at this
    omega
  have hmul := Nat.mul_lt_mul_of_pos_right hc (by omega : 0 < x.natAbs)
  rw [← pow_succ, show 3 + 1 = 4 from rfl] at hmul
  have := hE h51
  omega

end StrongFermat

#print axioms StrongFermat.no_large

/-!
# Signed normalization for the diagonal Strong Fermat equation

The homogeneous polynomial is meaningful even on the diagonal. Multiplying
by x − y loses the equation there, so the two equal-magnitude cases are
treated directly before using any descent or height input.
-/

namespace StrongFermat

private theorem unit_pow {p : ℕ} (hodd : Odd p) {y : ℤ} (hy : y.natAbs = 1) :
    y^p = y := by
  rcases (show y = 1 ∨ y = -1 by omega) with h | h
  · rw [h,one_pow]
  · rw [h,hodd.neg_pow,one_pow]

private theorem not_prime_power_self {p : ℕ} (hp : p.Prime) (z : ℤ) :
    (p:ℤ) ≠ z ^ p := by
  intro h
  have hn := congrArg Int.natAbs h
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hn
  by_cases hz : 2 ≤ z.natAbs
  · exact (Nat.lt_two_pow_self (n := p)).not_ge
      ((Nat.pow_le_pow_left hz p).trans hn.ge)
  have hc : z.natAbs ^ p ≤ 1 := by
    simpa using Nat.pow_le_pow_left (show z.natAbs ≤ 1 by omega) p
  have := hp.one_lt
  omega

/-- Reduction to ordered signed pairs with denominator x-y nonzero. -/
theorem normalize {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : e ≤ 1)
    (exclude : ∀ x y z : ℤ, y ≠ 0 → y.natAbs < x.natAbs → x.natAbs.Coprime y.natAbs →
      x^p-y^p=(x-y)*(p:ℤ)^e*z^p → False)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) = (p:ℤ)^e*z^p) :
    x = (-1 : ℤ)^(1-e) * y ∧ x.natAbs=1 ∧ y.natAbs=1 ∧ z=1 := by
  have hd : x^p-y^p=(x-y)*(p:ℤ)^e*z^p := by
    rw [← geom_sum₂_mul,h]
    ring
  have hsame : x.natAbs = y.natAbs := by
    rcases lt_trichotomy x.natAbs y.natAbs with hlt | heq | hgt
    · exfalso
      apply exclude y x z hx hlt hxy.symm
      rw [← neg_sub, hd]
      ring
    · exact heq
    · exact (exclude x y z hy hgt hxy hd).elim
  have hodd := hp.odd_of_ne_two (by omega)
  have hy1 : y.natAbs = 1 := (Nat.coprime_self _).mp (hsame ▸ hxy)
  suffices hh : x = (-1 : ℤ)^(1-e) * y ∧ z=1 from ⟨hh.1,hsame.trans hy1,hy1,hh.2⟩
  rcases Int.natAbs_eq_natAbs_iff.mp hsame with heq | heq
  · have hpow : y ^ (p-1) = (1:ℤ) := by
      apply mul_right_cancel₀ hy
      rw [← pow_succ,Nat.sub_add_cancel hp.pos,unit_pow hodd hy1,one_mul]
    have hsum : (p:ℤ) = (p:ℤ)^e*z^p := by
      rw [← h,heq]
      symm
      calc
        _ = ∑ _i ∈ Finset.range p, (1:ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)),hpow]
        _ = (p:ℤ) := by simp
    have h1 : e = 1 := by
      by_contra hne
      rw [show e=0 by omega,pow_zero,one_mul] at hsum
      exact not_prime_power_self hp z hsum
    rw [h1,pow_one] at hsum
    have hz := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
      (hsum.symm.trans (mul_one (p:ℤ)).symm)
    have hz1 := hodd.pow_inj.mp (hz.trans (one_pow p).symm)
    simp [h1,heq,hz1]
  · have hne : x-y ≠ 0 := by omega
    have hsum : (1:ℤ) = (p:ℤ)^e*z^p := by
      apply mul_left_cancel₀ hne
      rw [mul_one, ← mul_assoc, ← hd,heq,hodd.neg_pow,unit_pow hodd hy1]
    have h0 : e = 0 := by
      by_contra hn
      rw [show e=1 by omega,pow_one] at hsum
      have hdiv : (p:ℤ) ∣ (1:ℤ) := by rw [hsum]; exact dvd_mul_right _ _
      exact hp.not_dvd_one (by simpa only [Int.natAbs_one] using Int.natCast_dvd.mp hdiv)
    rw [h0,pow_zero,one_mul] at hsum
    have hz1 := hodd.pow_inj.mp (hsum.symm.trans (one_pow p).symm)
    simp [h0,heq,hz1]

end StrongFermat
#print axioms StrongFermat.normalize

/-! # A numerical interface for the cyclic height estimate

This statement does not mention Strong Fermat, p, a cyclotomic polynomial,
or divisibility by a solution parameter.  The separate bridge checks the
specialization from the upstream spectral input.
-/
noncomputable section
namespace StrongFermat
open Real

/-- A primitive triple of positive magnitudes, with arbitrary orientation. -/
structure Triangle (T U V : ℕ) : Prop where
  tpos : 0 < T
  upos : 0 < U
  vpos : 0 < V
  tu : T.Coprime U
  uv : U.Coprime V
  tv : T.Coprime V
  sum : T = U+V ∨ U = T+V ∨ V = T+U

def Full (k a : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ a → k ≤ a.factorization q

/-- A general height estimate on primitive triples. M must contain each prime
of order 1 through 5 in V. It may also contain other factors. -/
def HeightInput : Prop :=
  ∀ (T U V M : ℕ), Triangle T U V → Full 11 T → Full 6 U → 0 < M →
    (∀ q : ℕ, q.Prime → q ∣ V → V.factorization q < 6 → q ∣ M) →
    9 ≤ (1/3 : ℝ) * log T → max U V ≤ 2*T →
    (0.464:ℝ) * log T - (5/6:ℝ)*log M ≤ log 2 + (1/3:ℝ)*(log 2 + log T) + 2.861

theorem full_power {a p k : ℕ} (ha : 0 < a) (hk : k ≤ p) : Full k (a^p) := by
  intro q hq h
  have hh := hq.factorization_pos_of_dvd ha.ne' (hq.dvd_of_dvd_pow h)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact hk.trans (Nat.le_mul_of_pos_right _ hh)

theorem power_triangle {x y : ℤ} {p : ℕ} (hp : 0 < p) (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (hcp : x.natAbs.Coprime y.natAbs) :
    Triangle (x.natAbs^p) (y.natAbs^p) (x^p-y^p).natAbs := by
  have htu := hcp.pow p p
  have hlt' := Nat.pow_lt_pow_left hlt hp.ne'
  have hu := pow_pos (Int.natAbs_pos.mpr hy) p
  have eq : x.natAbs^p = y.natAbs^p + (x^p-y^p).natAbs ∨
      (x^p-y^p).natAbs = x.natAbs^p + y.natAbs^p := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow] at hlt' ⊢
    omega
  refine ⟨by omega,hu,by omega,htu,?_,?_,eq.imp_right Or.inr⟩
  · rcases eq with eq | eq
    · have h := htu.symm
      rw [eq, Nat.coprime_self_add_right] at h
      exact h
    · rw [eq,Nat.coprime_add_self_right]
      exact htu.symm
  · rcases eq with eq | eq
    · rw [eq,Nat.coprime_add_self_left]
      have h := htu.symm
      rw [eq,Nat.coprime_self_add_right] at h
      exact h
    · rw [eq,Nat.coprime_self_add_right]
      exact htu

/-- Numerical contradiction when p ≥ 17 or the larger base is at least 4096. -/
theorem height_obstruction (H : HeightInput) {p x U V M : ℕ}
    (hp : 11 ≤ p) (hx : 2*p ≤ x)
    (htri : Triangle (x^p) U V) (hu : Full 6 U)
    (hm : 0 < M) (hle : M ≤ 2*x)
    (hv : ∀ q : ℕ, q.Prime → q ∣ V → V.factorization q < 6 → q ∣ M)
    (hub : U < x^p) (hbig : 17 ≤ p ∨ 4096 ≤ x) : False := by
  have hx0 : 0 < x := by omega
  have hxR : 0 < (x : ℝ) := by positivity
  have hlog (n : ℕ) (hn : 2^n ≤ x) : (n : ℝ) * log 2 ≤ log x := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hn
  have l4 : 4 * log 2 ≤ log x := by
    simpa using hlog 4 (by norm_num; omega)
  have pl : (11 : ℝ) ≤ p := by exact_mod_cast hp
  have l0 : 0 ≤ log (x : ℝ) := Real.log_natCast_nonneg _
  have lt9 : 9 ≤ (1/3 : ℝ) * log (↑(x^p) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right pl l0, Real.log_two_gt_d9]
  have hmax : max U V ≤ 2*x^p := by
    have := htri.sum
    omega
  have h := H (x^p) U V M htri (full_power hx0 hp) hu hm hv lt9 hmax
  rw [Nat.cast_pow, Real.log_pow] at h
  have hM : log (M:ℝ) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) hxR.ne']
    apply log_le_log (by positivity)
    exact_mod_cast hle
  rcases hbig with h17 | h4096
  · have l5 : 5 * log 2 ≤ log x := by simpa using hlog 5 (by norm_num; omega)
    have h17' : (17:ℝ) ≤ p := by exact_mod_cast h17
    linarith [mul_le_mul_of_nonneg_right h17' l0, Real.log_two_gt_d9, Real.log_two_lt_d9]
  · have l12 : 12 * log 2 ≤ log x := by simpa using hlog 12 (by norm_num; omega)
    linarith [mul_le_mul_of_nonneg_right pl l0, Real.log_two_gt_d9, Real.log_two_lt_d9]

end StrongFermat
end

/-!
# A quantitative statement about arbitrary powers
Only the height estimate is assumed. The exponent may be composite, and
there is no hypothesis on the shape of the cyclotomic factor.
-/

noncomputable section
namespace StrongFermat
open Real

/-- Product of the distinct primes of order one through five in D. -/
def lowFive (D : ℕ) : ℕ :=
  ∏ q ∈ D.primeFactors.filter (fun q => D.factorization q < 6), q

theorem lowFive_pos (D : ℕ) : 0 < lowFive D := by
  apply Finset.prod_pos
  intro q hq
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos

theorem lowFive_covers {D : ℕ} (hD : 0 < D)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ D) (hm : D.factorization q < 6) :
    q ∣ lowFive D := by
  exact Finset.dvd_prod_of_mem (fun i => i) (Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,hD.ne'⟩,hm⟩)

/-- The log form of R ≥ exp(-3.4332) 2^(-8/5) |x|^(98n/625).
This works at every height, using R ≥ 1 below the input threshold. -/
theorem power_difference (H : HeightInput)
    {x y : ℤ} {n : ℕ} (hn : 11 ≤ n) (hy : y ≠ 0)
    (hlt : y.natAbs < x.natAbs) (hcp : x.natAbs.Coprime y.natAbs) :
    (98/625 : ℝ) * n * log x.natAbs ≤
      log (lowFive (x^n-y^n).natAbs) + (8/5:ℝ) * log 2 + 3.4332 := by
  have ht := power_triangle (show 0 < n by omega) hy hlt hcp
  have hl := Nat.pow_lt_pow_left hlt (show n ≠ 0 by omega)
  have he : max (y.natAbs^n) (x^n-y^n).natAbs ≤ 2*x.natAbs^n := by
    have := ht.sum
    omega
  by_cases hh : 9 ≤ (1/3 : ℝ) * log (↑(x.natAbs^n) : ℝ)
  · have h := H _ _ _ _ ht (full_power (by omega) hn)
      (full_power (Int.natAbs_pos.mpr hy) (by omega)) (lowFive_pos _)
      (lowFive_covers ht.vpos) hh he
    rw [Nat.cast_pow, Real.log_pow] at h
    linarith
  · rw [Nat.cast_pow, Real.log_pow] at hh
    linarith [Real.log_natCast_nonneg (lowFive (x^n-y^n).natAbs), Real.log_two_gt_d9]

end StrongFermat
end
#print axioms StrongFermat.power_difference

/-! # The uniform height obstruction

Only the statement HeightInput is used from the analytic side. All variables
below are ordinary integers. Coprimality is on absolute values.
-/
namespace StrongFermat

theorem large_cases (H : HeightInput) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} {e : ℕ} (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p)
    (hbig : 17 ≤ p ∨ 4096 ≤ x.natAbs) : False := by
  have hx := base_prime hp hp11 he hxy hy hlt h
  have hm : 0 < (x-y).natAbs := Int.natAbs_pos.mpr <| fun heq =>
    hlt.ne (congrArg Int.natAbs (sub_eq_zero.mp heq).symm)
  have hM : (x-y).natAbs ≤ 2*x.natAbs :=
    (Int.natAbs_sub_le x y).trans (by omega)
  exact height_obstruction H hp11 (by omega : 2*p ≤ x.natAbs)
    (power_triangle hp.pos hy hlt hxy)
    (full_power (Int.natAbs_pos.mpr hy) (by omega : 6 ≤ p)) hm hM
    (fun _ hq hd hl => low_prime_dvd hp (by omega) h hq hd hl)
    (Nat.pow_lt_pow_left hlt hp.ne_zero) hbig

/-- After applying the cyclic estimate, the only possible exponent/base
pairs at primes ≥ 11 have p in {11,13} and |x| < 4096. -/
theorem residual (H : HeightInput) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} {e : ℕ} (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) :
    (p = 11 ∨ p = 13) ∧ x.natAbs < 4096 := by
  have hr := large_cases H hp hp11 he hxy hy hlt h
  have hp17 : p < 17 := lt_of_not_ge (fun h17 => hr (.inl h17))
  refine ⟨?_,lt_of_not_ge (fun h4096 => hr (.inr h4096))⟩
  interval_cases p <;> revert hp <;> decide

end StrongFermat
#print axioms StrongFermat.residual

/-!
For p=11,13, a putative bounded solution must satisfy a large prime-power
congruence.  For each possible prime q dividing the right side, exhibit
a primitive p-th root g modulo q.  For every nontrivial g^i, give a positive
pair a<b with a/b = g^i modulo q, a^p = b^p modulo q^p and b*8192<q^p.
This forces the determinant b*x-a*y to vanish, contradicting |y|<|x|.
All integer certificates are checked by kernel reduction.
-/

namespace StrongFermat
namespace FiniteCheck

abbrev PairList := List (ℕ × ℕ)
abbrev Row := ℕ × PairList

def pairOK (p q g i a b : ℕ) : Bool :=
  a < b && 8192 * b < q^p && b % q != 0 &&
    (g^i*b) % q == a % q && a^p % (q^p) == b^p % (q^p)

def rootsOK (p q g : ℕ) : ℕ → PairList → Bool
  | 0, _ => true
  | _+1, [] => false
  | i+1, (a,b)::L => pairOK p q g (i+1) a b && rootsOK p q g i L

def rowOK (p q : ℕ) (u : Row) : Bool :=
  let g := u.1
  (1 < g && g < q && q % g == 0) ||
    (1 < g && g < q && g^p % q == 1 && rootsOK p q g (p-1) u.2)

def rowsOK (p : ℕ) : ℕ → List Row → Bool
  | 0, _ => true
  | _+1, [] => false
  | i+1, r::L => rowOK p (p*(i+1)+1) r && rowsOK p i L

theorem rows_correct {p n : ℕ} {L : List Row} (h : rowsOK p n L = true)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ∃ r, rowOK p (p*i+1) r = true := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    cases L with
    | nil => simp [rowsOK] at h
    | cons r rs =>
      rw [rowsOK, Bool.and_eq_true] at h
      by_cases hlt : i ≤ n
      · exact ih h.2 hlt
      · have : i = n + 1 := by omega
        exact this.symm ▸ (show ∃ r, rowOK p (p*(n+1)+1) r = true from ⟨r,h.1⟩)

theorem roots_correct {p q g n : ℕ} {L : PairList} (h : rootsOK p q g n L = true)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ∃ a b, pairOK p q g i a b = true := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    cases L with
    | nil => simp [rootsOK] at h
    | cons r rs =>
      rcases r with ⟨a,b⟩
      rw [rootsOK, Bool.and_eq_true] at h
      by_cases hlt : i ≤ n
      · exact ih h.2 hlt
      · rw [show i = n+1 by omega]
        exact ⟨a,b,h.1⟩

private theorem realize {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {r : Row} (hr : rowOK p q r = true) [Fact q.Prime]
    {w : ZMod q} (hw : w^p = 1) (hw1 : w ≠ 1) :
    ∃ a b : ℕ, a < b ∧ 8192 * b < q^p ∧ ¬q ∣ b ∧ w*b = (a : ZMod q) ∧
      (a^p ≡ b^p [MOD q^p]) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  rcases r with ⟨g,L⟩
  simp only [rowOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  rcases hr with ⟨⟨hg,hgq⟩,hd⟩|⟨⟨⟨hg,hgq⟩,hgp⟩,hrt⟩
  · have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hd)
    omega
  · have hga : (g : ZMod q)^p = 1 := by
      rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff]
      exact hgp.trans (Nat.mod_eq_of_lt hq.one_lt).symm
    have hgc : (g : ZMod q) ≠ 1 := by
      rw [ne_eq, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff]
      change g % q ≠ 1 % q
      rw [Nat.mod_eq_of_lt hgq, Nat.mod_eq_of_lt hq.one_lt]
      omega
    obtain ⟨i,hi,hgi⟩ := (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hga hgc)).eq_pow_of_pow_eq_one hw
    have ipos : 1 ≤ i := by
      by_contra! h
      rw [show i=0 by omega, pow_zero] at hgi
      exact hw1 hgi.symm
    obtain ⟨a,b,hab⟩ := roots_correct hrt i ipos (by omega)
    simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hab
    obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hab
    refine ⟨a,b,h₁,h₂,fun h => h₃ (Nat.mod_eq_zero_of_dvd h),?_,h₅⟩
    rw [← hgi, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact h₄

private theorem det_nonzero {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {x y : ℤ} (hnx : ¬(q : ℤ) ∣ x) (hxy : y.natAbs < x.natAbs)
    (hx : x.natAbs < 4096) (hd : (q : ℤ)^p ∣ x^p-y^p)
    (hab : a < b) (hsmall : 8192*b < q^p) (hb : ¬ q ∣ b)
    (heq : (q : ℤ) ∣ x*b-y*a)
    (hlift : a^p ≡ b^p [MOD q^p]) : False := by
  have pq := Nat.prime_iff_prime_int.mp hq
  have hL : (a : ℤ)^p ≡ (b : ℤ)^p [ZMOD (q : ℤ)^p] := by
    simpa only [Nat.cast_pow] using Int.natCast_modEq_iff.mpr hlift
  have h₁ : (q : ℤ)^p ∣ (x*b)^p-(y*a)^p := by
    rw [mul_pow,mul_pow]
    exact ((Int.modEq_iff_dvd.mpr hd).mul hL).dvd
  have h₂ : (q : ℤ)^p ∣ x*b-y*a := by
    rw [← geom_sum₂_mul] at h₁
    apply pq.pow_dvd_of_dvd_mul_left _ _ h₁
    apply not_dvd_geom_sum₂ pq heq
    · exact fun h => (pq.dvd_or_dvd h).elim hnx (fun hb' => hb (Int.natCast_dvd_natCast.mp hb'))
    · exact fun h => hpq.not_ge <| Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp h)
  have bpos : 0 < b := by omega
  have h₃ : x*b-y*a ≠ 0 := by
    intro he
    have hg := congrArg Int.natAbs (sub_eq_zero.mp he)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hg
    exact (lt_of_le_of_lt (Nat.mul_le_mul_left _ hab.le) (Nat.mul_lt_mul_of_pos_right hxy bpos)).ne hg.symm
  have h₄ : q^p ≤ (x*b-y*a).natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr h₃) (Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using h₂))
  have h₅ := Int.natAbs_sub_le (x*b) (y*a)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h₅
  have hx' := Nat.mul_le_mul_right b hx.le
  have hy' := Nat.mul_le_mul (hxy.le.trans hx.le) hab.le
  omega

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
private def cert11_0 : List Row := [
  (1637, []),
  (67, []),
  (907, []),
  (1019, []),
  (1163, []),
  (271, []),
  (353, []),
  (2027, []),
  (2699, []),
  (311, []),
  (19, []),
  (7, []),
  (2180, [(774380972220177248201044, 2852330683713517009195168), (15887975695199424890798, 54385149654464325408399), (47189330626502584830317, 203007928809656350009470), (72380113632841212673155, 218186689846120449513906), (29355366928103918626032, 127654998782886976522141), (9805014629053940035337, 34237742849282464739338), (23013102882994345890298, 75710003861949646150211), (28183375308604622150375, 92775788236587806719877), (15883818710552614238610, 54065345629367565363693), (12824382125779966039760, 40995698432261705003316)]),
  (4021, []),
  (2677, []),
  (401, []),
  (3933, [(16749049354570650820182, 64244439278696727074184), (29826455413485644103485, 120038372955332932764635), (20383896967842111642430, 77348699146021327188368), (16598151983723171857156, 51247354798419740583888), (37479408843037768105356, 129837378621675044824688), (22519158883519499248554, 71339556730353735526472), (18124039356471894351399, 68999623334750676924859), (16295069121673443568790, 56015177445316636185380), (8133107235106613194183, 36072583303444930991811), (45111836218898030750645, 163647303235931856148732)]),
  (43, []),
  (163, []),
  (997, []),
  (59, []),
  (97, []),
  (47, []),
  (661, []),
  (89, []),
  (113, []),
  (2633, []),
  (29, []),
  (774, [(16317728976907774278845, 60999908772044835671825), (8737299041707312747578, 32828340829358027642537), (15478758502066413888561, 47897858772254600143640), (12062863287733018300568, 43628526403928907383279), (14608780198996913748746, 47862645968569038270149), (15066933138409571209260, 60445660529444969385153), (19927792305535369906441, 64286110219954164157870), (21982489894622297293744, 72437555059121458270908), (25917814849848599221065, 89865594566825254079314), (22528313035715981693182, 76683724228694092226333)]),
  (23, [])]
private def cert11_30 : List Row := [
  (1571, []),
  (53, []),
  (373, []),
  (3911, []),
  (107, []),
  (13, []),
  (7207, [(18556312408102140342704, 65572302523820125729345), (77862181589146195526084, 337158158478542925983192), (143354957811116863724184, 544979381416317123436254), (16196589312100967402760, 59782876919796233812041), (20987090734726107238244, 69285060603257337011434), (42891331609957881645444, 134771786447203783094107), (243613161764531953898703, 949759394511994959634417), (20176645390361373357341, 78677757480352968760997), (9326158357730991131872, 29799378931120212380346), (10930032559436039090927, 47318973768401177558905)]),
  (3889, []),
  (863, []),
  (277, []),
  (1549, []),
  (1289, []),
  (2429, [(12290620998625666789638, 48702265189239432393265), (102470476196366040556441, 346445206033058668159720), (10126834340917989578170, 42055833077700824555496), (36415753490244472158912, 131014157178525900957476), (40006609717025283098804, 132422568684032872014113), (9398818879688382989035, 39158878957587471110455), (16390194402396660054332, 68453013652092186618781), (16026622056797198824243, 55702323876244256540698), (12207139619998317787109, 48589692008762114288972), (11889721619765497892720, 48486840512440374914708)]),
  (241, []),
  (151, []),
  (769, []),
  (1097, []),
  (71, []),
  (31, []),
  (3823, []),
  (509, []),
  (953, []),
  (331, []),
  (181, []),
  (2742, [(161795414906452901401343, 570256276018745116141216), (48761633294779775033182, 151022892320006222459135), (21459577918039362965303, 82276030813356988771706), (12407149950975054482497, 41401331552447136873898), (22153937761947603867668, 75385242561335782408309), (7883183232903012920639, 24771506447413638310177), (13629399743615884329340, 46019501602787933304130), (30784680239142139972382, 99939148811319879751389), (10855878831812478367000, 44220275399751425213315), (13978558846732412791745, 45972214145706070265277)]),
  (379, []),
  (29, []),
  (3779, []),
  (6991, [(12751794584632273908274, 41300125436276906978999), (25707407984816547384200, 87618839194464589652647), (5465308034502620206363, 23732826520666463076287), (14516643592753671174935, 59411380301566300039918), (16716357294876302744526, 54190577807150680022177), (15703733168555273202419, 60777283093951046271652), (8281112907261876548381, 31644286366837995475139), (60842590090446358095062, 197768766832095935192354), (29660434604995222260501, 96477069541406036461900), (11503790985951100192797, 47148193404646710598028)]),
  (157, [])]
private def cert11_60 : List Row := [
  (43, []),
  (17, []),
  (61, []),
  (1873, []),
  (6117, [(10575566170563364681868, 44866207679635097587300), (7268567803405363476153, 29710434260192881363126), (23514316078791325111407, 75265551768430757431671), (11197389851832663859524, 43042990542479662869223), (31627500893912114982486, 130302721622602574818997), (14553778898916952899943, 51066507221675863049318), (11369197926030372175321, 38455045434035388500232), (6420609989983087901346, 27381314872613035074497), (37819320266308085114369, 156206062527074397620660), (54263463081647169886757, 232865925486732336602832)]),
  (83, []),
  (2958, [(13724497034387245347814, 60593110747891440785653), (13151359560856761201286, 50967669989363225114169), (8698587242708275973251, 32242759686500681191779), (9227784521997366749951, 29529876580419961170288), (21735206191900841218813, 73481384622856680976952), (13672833389363314457622, 44629787735878734595293), (23931040737437473145382, 87463747522441696537456), (12341581479921427474017, 47356928154742455612270), (12093706936397038723650, 43845702649290899870442), (28025232062738022669037, 95530954020848988085783)]),
  (19, []),
  (67, []),
  (79, []),
  (1483, []),
  (617, []),
  (4149, [(23048226006291822419220, 76356756169956358530536), (9806482811874231383358, 36084698927896705497040), (36126876388686022817170, 155613341761550278626239), (23256497899072700675273, 90721943656495674733869), (6469290944141024642682, 23100283626908353811963), (26047147839051358335868, 114693235247957326688984), (8706223213180319715596, 33553267539293880618496), (117773797653128380028952, 454604597684569469279754), (34255824074597535419740, 125230609885623262813601), (134578265036536520590367, 545561728611551450464494)]),
  (3691, []),
  (13, []),
  (23, []),
  (6475, [(21745384871747942314459, 87464951662398486414817), (5121132117229346446394, 22303694502079695429380), (170880136981098893110321, 682005105173268714792832), (11622085625305221177040, 40508629666538422757226), (21476271670722070862425, 90139390895908949941213), (5273792195247795802394, 21973245169701475303819), (15198566316728146764099, 54377157799824830557860), (10446784814110214857684, 37613598496248441732778), (37023689695836228799221, 128714802521602982252261), (8524375969970391453096, 28063853133676582383576)]),
  (1223, []),
  (431, []),
  (59, []),
  (487, []),
  (521, []),
  (1687, [(200819769672664502603186, 682618893355196881483582), (16983326887591705325904, 67506542775100729676937), (10575478993372530457997, 40275609409153382227116), (34580189499808266443154, 112609474434893652096389), (12282564809824780324752, 41791405410723362202104), (23365037398997317919413, 71840993355983809100193), (16061844523100906752459, 50714417190610176575832), (11334022668359153781280, 39115237837643954941647), (23462093667888402386118, 73440136198378627925737), (9895639847619148236273, 35611968947719354870529)]),
  (101, []),
  (137, []),
  (29, []),
  (127, []),
  (139, []),
  (1031, []),
  (1201, [])]
private def cert11_90 : List Row := [
  (1439, []),
  (449, []),
  (797, []),
  (3581, []),
  (5825, [(7095461906352263793831, 29824190446895002371754), (6266290999813921363051, 21495504238426064415612), (15132430884788452610868, 47334096091797778145097), (26724344962322269071098, 84802209495183343633448), (5516833832053534456303, 23351523491922899225357), (12907925578202129204467, 53806720324146358484975), (7995261147531441847451, 29824366405252837040788), (36355206567577803557260, 138250182292526932884491), (14992418760116699617598, 54857196441771774155786), (8867024183404892567266, 33299080671121189768617)]),
  (17, []),
  (5899, [(52462919102549465441503, 177572246225897065047842), (9476576455703070234709, 34460557184141343667369), (7407040799713071383030, 30885125385350649490756), (22359194826327421029244, 94840546340244821154416), (18507271917761247604538, 63688345845930221418967), (5499629162948813791841, 19664132917608772790586), (8439216136151439336871, 33287772730193546124871), (9825484894909860178712, 38045061375988425421414), (7188993615366597575491, 23300828411152441229015), (35379167811580055483774, 155589685616832962568460)]),
  (3559, []),
  (103, []),
  (887, []),
  (109, []),
  (131, []),
  (1009, []),
  (43, []),
  (2347, []),
  (37, []),
  (3100, [(10383921819689943358850, 32452362854676739916060), (4648485345476701271663, 18390984401394293955497), (8790327856739571586834, 30823013804893999673871), (6933341110566676976039, 25656963751494872996797), (37534353531965866905162, 132406658372571732287902), (5856665654211259139708, 26769730941563376659652), (7942065493089104357102, 30650927802668918827667), (6418524866354587205324, 23574932724217089359277), (8831132930418377536730, 35463188537516734995770), (13366709448357521461677, 46335732550272484924003)]),
  (73, []),
  (4800, [(27185485147442902323993, 94008913180618630937291), (7881789846629149396120, 27834118992300689661293), (6899848948534764978053, 23341607365499924408281), (6745316283336825657657, 26139445335920711387627), (127709892946524889101497, 401946019443509647528495), (43252606813680372339764, 156683496929246460031562), (7142104365306536169497, 30528317303860221173886), (14687250327022849474756, 56279038276897116365436), (15574447756649955956292, 50863724323511842135377), (4525045839371437083859, 16988456139779512426924)]),
  (499, []),
  (31, []),
  (1741, []),
  (409, []),
  (89, []),
  (239, []),
  (173, []),
  (47, []),
  (3449, []),
  (97, []),
  (191, [])]
private def cert11_120 : List Row := [
  (1373, []),
  (149, []),
  (2281, []),
  (61, []),
  (359, []),
  (227, []),
  (523, []),
  (1697, []),
  (251, []),
  (199, []),
  (193, []),
  (281, []),
  (736, [(6171875769793204093787, 23516096748059709120577), (2275780140022732208765795, 6864611301939853784407579), (203877261711310293297917, 621752747136090341107598), (12693800498205389144158, 44757575754929401173932), (4292508034847772348823, 14422142022784378639304), (9279673489487141083459, 37711501656322988249551), (4191819973946427484515, 14149917706437560831235), (7112280412372190653282, 26897469741568169779095), (4960514723979482268797, 16179873517969644476108), (4480274385132614298076, 18443784383314833896171)]),
  (3361, []),
  (2237, []),
  (67, []),
  (5972, [(15313447466458581431929, 66402992069994244270558), (5642594812346614833368, 18306157274152049290795), (5694615824253822084687, 18267335854976662232900), (20118809128382132582792, 73984052622213148741198), (6495644789186533973717, 23038274478438338529493), (4910638146446720047006, 17315613680418058225352), (5979293932351516971130, 19848198411085482087702), (30056286661594169759676, 94201821705863738160356), (51260582624688248377015, 224482493937885498794283), (12253464315430303078613, 46808780074958779041624)]),
  (53, []),
  (113, []),
  (13, []),
  (443, []),
  (107, []),
  (179, []),
  (29, []),
  (41, []),
  (659, []),
  (43, []),
  (821, []),
  (83, []),
  (1091, [])]
private def cert11_150 : List Row := [
  (1307, []),
  (233, []),
  (167, []),
  (3251, []),
  (4941, [(5005689060229768713405, 15525041428816844732003), (9144368862164716577957, 32601549822184664501010), (5532565669595054055763, 18059044437035228625955), (5270374919620381945796, 17729835542385838329627), (4397752696373385675083, 13988475329888534568433), (489703915161653215132779, 1869509658201042756381544), (4986638274903591638827, 18641555392504093242845), (4085829550685465826930, 15568805344926796400958), (4841728762471366151377, 19096349715981624716065), (5829607692984315508332, 22752520901744091172492)]),
  (5, []),
  (3015, [(5055540247553353971117, 17238401273364826220527), (4424100676580338852299, 15386868100044101525308), (7125918386828898499064, 26789150616375613992923), (2903095933677782703690, 10980618506914168600048), (5948771504378239109307, 23781662407050052750039), (4291695970212836530789, 14584216137475524105234), (57545322195246980674662, 232064830736554555773114), (5309547941413748883277, 17745128941416501451217), (3853286156493160001782, 13518327904548251263736), (25690964892936921845020, 96057656488622976433406)]),
  (3229, []),
  (307, []),
  (1609, []),
  (257, []),
  (1069, []),
  (337, []),
  (47, []),
  (709, []),
  (13, []),
  (1435, [(47528401654713231518025, 209718456226319949708282), (4925179609044696092840, 20495555452757757200473), (17412842833376700577783, 53412780151878978715851), (5898949275409407292208, 21451033019153001615924), (4572052792538498970367, 14363843478685209047275), (4447190422379667687630, 16253305420036531261700), (4033547518655256185445, 15724037538432978701186), (3451175922556881862637, 10572841606987869528727), (4487114023522164901223, 13858613407707324226363), (44549269208967759676061, 171021585209418764201918)]),
  (23, []),
  (44, [(5208064168993124266419, 21436261872531674689670), (3200105896726940032807, 10741278264427132953705), (25929371390663923919726, 108408286505135835538214), (11711378920927481099432, 37457502343138719016286), (7018362080289625880217, 26341707554963500996907), (2429402807310387076932, 10445369626236749813502), (4924961872874158210227, 16027406507396351425034), (3588856510685332386282, 13153087028216039800151), (6094028839590720503072, 20730431937913898260699), (4217285862026646761015, 17232673771730400556683)]),
  (3163, []),
  (421, []),
  (197, []),
  (31, []),
  (349, []),
  (4387, [(19503345714610448142217, 77725017033675521284752), (14712627425851130018964, 53292399007133095235526), (9299333208180586407206, 41370893040063522730975), (4917970870414954601225, 21139626457361237346341), (5125029981230364613381, 16317766502550741521083), (4096118765978374287473, 15419055840109171998378), (4352579293719715595041, 18171224199365796731290), (4314261184017655219332, 14128416378719363976995), (2843366064530716317382, 9749447192626647773933), (3588409257712207599899, 14157175179340940296210)]),
  (313, []),
  (2083, []),
  (3119, []),
  (479, []),
  (37, [])]
private def cert11_180 : List Row := [
  (73, []),
  (163, []),
  (229, []),
  (1543, []),
  (101, []),
  (41, []),
  (877, []),
  (383, []),
  (2039, []),
  (71, []),
  (53, []),
  (13, []),
  (4627, [(39936643940455176685321, 131192108926576569108249), (29683189673243679351298, 125220028841760141863061), (4679317501805536991751, 16107888352534805585975), (9986667728611142163362, 34834301881573631927498), (5397434491805465640330, 19521307931952670233689), (14499496708794886314231, 49735974825978531132192), (5418671194239491702430, 21230735983149115658141), (7278441086713679214196, 22747826260275089840978), (3713201395460999827628, 15696836263817876100393), (4736851443285000786104, 14247920820539054427758)]),
  (433, []),
  (2017, []),
  (151, []),
  (1726, [(3242151255435845967578, 11015178058008885725646), (21518664508139271956543, 77931378649826362426582), (3437770000698194196169, 10185047642979731664340), (2299601578230471329004, 9095160167312386434626), (14324410105616983663584, 62733875438293600155805), (6528120514071604576066, 24748837518729283006070), (3968071276913050487886, 14126558067970004208192), (30123704563210037462880, 92050272386786302348441), (133367220301794750422285, 472202620553039989700867), (10758605344183592070719, 36229731311604450001865)]),
  (59, []),
  (4122, [(2718632398203025938829, 11039276215284598939855), (4346547150147651959386, 14196040040512487439090), (4513803794288207553636, 18948618747982234890342), (2835040651009589549528, 9026702079990632894254), (4093788983548494065519, 15215692811142599861026), (2326650027991723598369, 7847253319042385684718), (4711755058800949259539, 16298401220142532294386), (2633065743765104753162, 9354309002809526100121), (3292922028797330824367, 10741403797433734643167), (15367234977567884801006, 46959572370692727060099)]),
  (1499, []),
  (19, []),
  (103, []),
  (89, []),
  (31, []),
  (457, []),
  (593, []),
  (1973, []),
  (211, []),
  (227, [(5031644935467569525570, 17953408699534779190421), (1636273786487419472292, 7205467242165882680250), (5319718340393742687593, 17942444025454139327937), (3006095982946408593959, 10855594604595908306415), (3996345811893770102173, 12787469286041680994465), (5268690742389487934625, 16889598549778047229655), (3039259370212698577275, 11200674870090887805540), (6872605356324828064521, 21542002712506476634792), (9714464176217449416270, 32170930971392522830708), (2186851015604650140226, 9515609262174399349389)]),
  (109, [])]
private def cert11_210 : List Row := [
  (47, []),
  (733, []),
  (1951, []),
  (127, []),
  (17, []),
  (97, []),
  (157, []),
  (223, []),
  (643, []),
  (19, []),
  (1153, []),
  (137, []),
  (1708, [(1774356364051083126523, 7474327839771993253198), (1780959360323323003216, 6136467086564003671312), (32408038338314486283998, 137006605687162936003411), (2675861654328719148681, 11216545050119371841466), (58325544679067466744249, 200621060895586719884269), (4398083954803760565591, 14798477815702416336914), (4111254515925059128669, 16268044453399493785884), (3270210447125372020788, 12955264361502679667286), (6529977305928454840462, 21181180724122656782149), (3776070457100308525828, 13071747941264940811757)]),
  (1433, []),
  (1907, []),
  (571, []),
  (139, []),
  (79, []),
  (811, []),
  (2833, []),
  (29, []),
  (83, []),
  (131, []),
  (937, []),
  (181, []),
  (7, []),
  (23, []),
  (2789, []),
  (293, []),
  (463, [])]
private def cert11_240 : List Row := [
  (1109, []),
  (2767, []),
  (263, []),
  (53, []),
  (4772, [(2767127245799984451753, 9807703734598988335857), (2782970675372242464201, 10591849700223959384086), (3130111215528474020616, 10453514805859171692379), (4505115632429892590895, 13824988571822553402016), (22899518484686756686883, 80291722445514112869931), (1587565189216519048382, 5478929510362793416787), (3435695917563262381935, 13912509126319384469537), (1373595565664288904524, 5512342303594456544354), (2630375620075619350790, 10654533596250479409111), (1217940649762405727703, 4570773088191744582908)]),
  (61, []),
  (463, [(1422451658933929794368, 4818048115369020401403), (2468830093760282581494, 8982587332257085480489), (5774452760512168483030, 19857579844826624727926), (3007993665035756247892, 11756682667321659993068), (1824951061985798188632, 6461813551281416332700), (5088966438682681657612, 18056652955918711771953), (2227927951187830755851, 8250289151513530673922), (1627968236392846233732, 6836654401107262395569), (2699783858754338047319, 9768154602875829295051), (6386394433535522865842, 22400640041757298421172)]),
  (1367, []),
  (107, []),
  (389, []),
  (1087, []),
  (113, []),
  (5336, [(1740834913504361994215, 6696601822357491305435), (1043360111086542098489, 4381764637735101812357), (7466474232947598965608, 28993291327948452619404), (1362457205137573849250, 4946258897094010824595), (6119773298842368785674, 22828399958099924142860), (2345332179709052108623, 9098630985129478545775), (5254210068831492810158, 21654549450307336185133), (1290711516114637760116, 5686888600002982349516), (13066329265236849871430, 52387357242855854283837), (2916236814738612082435, 12628700681587355431751)]),
  (73, []),
  (599, []),
  (269, []),
  (59, []),
  (47, []),
  (1393, [(1678802113477025224518, 5714079816883473328540), (2880505020005569654583, 10830395277808424726216), (1799037500467873976353, 6212926814741828589066), (1551677852981589685648, 5370029209404689400725), (2098117440051439954003, 8398694246129508725214), (1220008358357713645877, 5060066088645183774186), (1902535287559159868033, 8101112698698864269427), (1859776692040087552112, 6621519373524236493631), (1238346882535768774492, 4290467766728169616306), (5017232979886087959620, 18992361349842867742715)]),
  (29, []),
  (71, []),
  (2657, []),
  (2169, [(1423953004694699724567, 5873716249213923700613), (2528667224335725821958, 9346205216804639920995), (1120306569438391997851, 4203395119113145757183), (968587259212366977762, 3446571930246610994860), (1783551581716226185668, 6465409425989267082141), (1368277849544479663801, 4835046230141251479651), (13354135300796789578626, 55819070074009811186024), (1909636576004789205926, 7343175635701693550994), (1236667659610538773035, 4076846338596049800769), (1558849655146558772341, 6205525709892722573692)]),
  (7, []),
  (5156, [(1496599361565622770576, 5773930176278775534116), (1226226093648516458726, 3905827538380674929041), (989006773268219873672, 3641658629355287001597), (3432707237190477716315, 11571931257104997138406), (8485263776606859461862, 25667424360085443108697), (3187697112477452313917, 10634667715076081187462), (1397513155039472178232, 5696531678788623056041), (4522332163106657700322, 16886985179916253270992), (2586124474823482573980, 9320811925486462841773), (1413626792241889417293, 5921727857475133165758)]),
  (31, []),
  (1753, []),
  (41, []),
  (1343, [(1955566890880713467219, 6019698614676328512915), (3046350906108158000952, 10612441528923173222228), (3289272669618208291645, 10139091127589838652171), (1313294187697864789095, 5253421171524020080741), (1554257803302947031876, 4798439351530986272610), (1672340729026653080685, 5622456511774065816536), (1776312911922581620083, 6244984037966395413360), (1151071515132768656857, 4581355607158284527290), (1021899730893623593492, 4305926498329378198307), (2251208781988711020581, 8925826681869344195782)]),
  (67, [])]
private def cert11_270 : List Row := [
  (149, []),
  (1301, []),
  (577, []),
  (2591, []),
  (646, [(1285762695154050719076, 3967649570833941701350), (1855998570767092970733792, 6906820791426731902431770), (1376836070042636139885, 5180744620158649332870), (1256174017256671345555, 4977268725248796590856), (1163764999532470765798, 3632744272182353397148), (5126950253458861459010, 19776748771322500015674), (4079046138256521557507, 13711260680817201593523), (1218042297455420084179, 4621428899608643134544), (1319130564926943705540, 4115746430670096724803), (11774017019976702685920, 38198518129034310695597)]),
  (43, []),
  (271, []),
  (367, []),
  (1709, []),
  (1279, []),
  (1021, []),
  (283, []),
  (23, []),
  (317, []),
  (241, []),
  (101, []),
  (4924, [(1869534506907736044776, 6490455608211328226524), (1801507035956832951786, 6950224987408751248571), (1359370460220501303370, 4358675008838544502139), (2839653833275236570255, 9190473004267359313186), (991874063383919877437, 3367597859106812017921), (74201917165869040753451, 300635045679548452229515), (787246182742450779804, 3287179879916554233419), (70045300700008296564798, 221129698197318989991072), (753992752575293577745, 3034420149321800894309), (1929444502772083765506, 6619558773737471229709)]),
  (419, []),
  (173, []),
  (2503, []),
  (37, []),
  (89, []),
  (3763, [(1383008432686120542842, 6098905047903317246999), (2024316532118936759297, 7152610190699291670695), (870431287425161976404, 2852316718322462524282), (1362194116376262136156, 4834918932465736740438), (4849382389856074272621, 20141268902214325180323), (723506750945161522389, 2832896805311855187439), (1377219871449140206756, 5335876755864070340452), (1583503191146180564074, 5031587613632081740505), (1192480999237553950672, 4730473155005427457425), (2401951603331642567704, 7363657743383316266024)]),
  (827, []),
  (1378, [(1640891330532629587795, 5507800909011792929255), (7414928513699311124432, 25721138700006191692622), (18671947614661115956525, 68854767611611599081780), (1757329491500293331009, 7107527702733898548911), (1108687882968884420092, 4698955672941703420237), (1778503032412560767433, 7534142479455435131677), (1375851683157779444166, 5968441322572176069587), (1165272730746886906491, 4449015464928951366534), (906871670636165724331, 3634285580213347325926), (1673273536784599514391, 6464805687895370035569)]),
  (19, []),
  (53, []),
  (2459, []),
  (701, []),
  (17, [])]
private def cert11_300 : List Row := [
  (977, []),
  (2437, []),
  (1621, []),
  (1213, []),
  (103, []),
  (23, []),
  (79, []),
  (601, []),
  (41, []),
  (2393, []),
  (191, []),
  (397, []),
  (97, []),
  (2371, []),
  (83, []),
  (59, []),
  (277, []),
  (29, []),
  (109, []),
  (167, []),
  (311, []),
  (179, []),
  (2162, [(2210365589243287973700, 8352811908128494643010), (7341015795172181713121, 22685331233838324445710), (2061498725958512594932, 7469418650246232904679), (2529403361662871480812, 9102540600639978710521), (2064374476759525754757, 9149123006308255357732), (918780163503412083648, 3127590382465296241359), (660045644761380612399, 2517818835367258746889), (523987435165547525108, 1559782890527921777701), (1675716739044671529373, 5269526534629506306276), (792526852855936950006, 3004688966098370114976)]),
  (193, []),
  (2132, [(837797627762568049558, 2797278980325079024281), (6428603477104707639017, 22933225840282749468723), (5820683086347522117733, 22586353659842489931934), (679756092428616204204, 2394942677556677465541), (703179581264474174812, 2765252412421887252794), (816207808666739057197, 2967521049206815693304), (1776708630768673304889, 7160409076477109637653), (486669849776823152214, 2043837589311164907321), (425648905283225802171, 1649088866670296650979), (764792721549614780693, 2436689265471322010615)]),
  (461, []),
  (73, []),
  (37, []),
  (199, []),
  (761, [])]
private def cert11_330 : List Row := [
  (911, []),
  (71, []),
  (1511, []),
  (19, []),
  (347, []),
  (5, []),
  (67, []),
  (2239, []),
  (1489, []),
  (557, []),
  (127, []),
  (739, []),
  (285, [(2675468551362652115886, 9636025359514698051350), (1260069346288756534474, 3929728416147033003785), (711981339004658512455, 2230752166779473535821), (720014664639176417274, 2826523177458096866636), (984280206294566395204, 3091491266965194740194), (7666869145991019443440, 32300898549610697468662), (2024837086741007018446, 6936414605586790419863), (872499707419042597275, 2721360157103038923035), (499328712198886098433, 1785487828644262430210), (2449733769550765539819, 9173670297458992976680)]),
  (1103, []),
  (163, []),
  (439, []),
  (151, []),
  (13, []),
  (3599, [(457467565382589308807, 1504105272906405091438), (440699452152358925355, 1418823223250590250942), (593978441887764101927, 1850198961866033629611), (405932281666804100036, 1584695321813180883153), (406544296172913283944, 1295031356425865127006), (1289823131965322449685, 4087605088086925732022), (2444868570391277454009, 8800838233824383759394), (4703737249343247643750, 19176407659689136374659), (5861670815186487642879, 17802393283490123119204), (875172375377199400603, 2944214814365083091492)]),
  (53, []),
  (17, []),
  (47, []),
  (227, []),
  (239, []),
  (613, []),
  (107, []),
  (1423, []),
  (2129, []),
  (137, []),
  (353, [])]
private def cert11_360 : List Row := [
  (13, []),
  (43, []),
  (467, []),
  (131, []),
  (113, []),
  (139, []),
  (2045, [(293485594089583529255, 1278828864166814912738), (420667730320434108585, 1459365129255183953885), (551180398492401646592, 1808763715110199076078), (438542301327231606639, 1402628359862195366988), (1087506080906206026343, 4466584082114299150697), (3398540446306823517443, 12605461888308670889260), (491336479632168045938, 1834035214992293845152), (616242951605988274483, 2665810398017970379900), (416598106185733522519, 1708693728362397756723), (1152481282513423146503, 3744204909521542420543)]),
  (61, []),
  (197, []),
  (2063, []),
  (823, []),
  (19, []),
  (100, [(629116414169241533196, 2540593967957265126688), (642884860872770274982, 2349273061561667700400), (4884842236203274499564, 20411475303395890404852), (311201665834178534139, 1157533173182660546718), (264490156751731443564, 998025902810968119381), (4327118739629765409360, 16439633068683577061162), (1023941672236845557265, 4432509942960718519079), (994118812382653904506, 4001537636914299647226), (350410538285259065006, 1116615571552314885704), (279828957102402303297, 1234235340031228424246)]),
  (157, []),
  (59, []),
  (29, []),
  (920, [(612377939638823095776, 2105143167677534562322), (10194925882934680016276, 36742088178188520852974), (260728536196603854662, 1041800433246803055614), (348430724987719094129, 1301504332677435650980), (474064691819919454827, 2068635392317013490007), (4781887702991398386933, 20610044213661870893439), (399988754355908147485, 1267703674997187486950), (441445228959462130498, 1611057410209618179975), (696305388995371129295, 2688920921329733105177), (341345685582162277461, 1274717571970165345410)]),
  (673, []),
  (196, [(244022730033975289770, 910619676502908229022), (272557292254695020192, 815568949088873479450), (293218581972882764201, 1028119423272127035739), (397145963308025894580, 1285239880418904667475), (377073149158646400949, 1458884006357380246706), (344406843668764501561, 1225187512864350552805), (1436769270608973321508, 5521839369337462582405), (1224219108886260598548, 5361480045964403892169), (2075738243908287980428, 6995712883308534631863), (433721926010438489814, 1614074684013763637533)]),
  (251, []),
  (89, []),
  (1997, []),
  (569, []),
  (331, []),
  (233, []),
  (79, []),
  (101, []),
  (491, []),
  (2650, [(216415361341566004249, 729645802767820694237), (201003478093503754180, 851773999896803337817), (1161170978890882396096, 3676116681924668801966), (275360326996389502509, 937314253450062192359), (9170320624135344311629, 29935999288699354861050), (700636643036675684431, 3028888768826370370356), (257833499824884347943, 900058078613408960677), (1018289842354272624177, 3664569045384742229007), (983834730183161861244, 3559486669634464509559), (1127114184305406362639, 3976642499765717552785)]),
  (31, [])]
private def cert11_390 : List Row := [
  (41, []),
  (971, []),
  (1291, []),
  (1931, []),
  (9, [(493375301350977592078, 1960877826421883587005), (552465465617831519755, 2300305270891254419052), (190120972399559435934, 788769497078244333398), (231395687476423553126, 738870437361224657516), (296135898139690720965, 1293076409833648071012), (237290815022693850673, 817041742696758250021), (312973965930876488445, 1301931872190352799287), (530692834090599043929, 1689960185800087268684), (581757110573930017688, 2325441359053698580005), (303098238041351496780, 1154016270442162708571)]),
  (5, []),
  (547, []),
  (83, []),
  (47, []),
  (73, []),
  (757, []),
  (37, []),
  (71, []),
  (67, []),
  (43, []),
  (373, []),
  (1216, [(210525258685397977714, 804134207735380781758), (291030375713176032043, 1023629330719982585836), (306211797526108026464, 969141991952137681701), (798817544930216820179, 2846490924402980018483), (441328240178490929658, 1884752148879770585760), (291797922149419196446, 1134934898466762652146), (274741378632020971128, 1184065621939546618746), (165203125015846336685, 660115707491772885587), (176960973529176377951, 736201545703886427130), (399879953583387855999, 1696416124499137004557)]),
  (103, []),
  (2251, [(27953254071659579606186, 124875284824658260735258), (281864449978818430526, 1015683213025739131412), (225738915869888668831, 749487678116720649738), (350266985818889560558, 1354988394274740156864), (153324428946546772434, 599924598005277158292), (488008136223053867164, 1676684073380945183130), (142872303761377213509, 528859209784158472729), (1256950286298754427545, 4004200513881190770486), (167178610192228927835, 619321536605817407225), (271082558919605167349, 1165824481094565240500)]),
  (97, []),
  (7, []),
  (229, []),
  (281, []),
  (607, []),
  (2304, [(279873860897519909289, 1034345644874875260810), (251617997169869358926, 805249338150194347646), (276074984957386814841, 964179253987588214278), (235804783041578231401, 760433041190309033265), (162003904784290545036, 602419719298643643922), (426339278835879555068, 1339154669016117220689), (410656723721328448929, 1422655116168384132336), (123544859602981069018, 476415107973527345334), (452520492372641634459, 1589149486397158723270), (185426665128721603660, 805294308672382078408)]),
  (181, []),
  (401, []),
  (257, []),
  (211, []),
  (149, [])]
private def cert11_420 : List Row := [
  (31, []),
  (1777, []),
  (1181, []),
  (883, []),
  (503, []),
  (13, []),
  (223, [(411511050274449661378, 1700210409635076423185), (294182856602733009050, 996537915221048841533), (661799308636403848803, 2162582327712084559642), (318278380163229940480, 1067463819237679338410), (108848127799939192861, 387144017829283290056), (354055610647166199861, 1305282003430429072756), (923497459914658912596, 3557300095180323695684), (277919721779922471876, 1041911460133372645259), (277532785206445035886, 931837610815468861740), (147916190739130728845, 596223872656799909332)]),
  (109, []),
  (61, []),
  (1733, []),
  (691, []),
  (41, []),
  (2331, [(151715237141348803266, 621780810670443859015), (1414469198382555461222, 4550667872104237814230), (670527011046983131228, 2356425079482410993490), (284655754515921849063, 969234571464646531037), (159177870881424217615, 572632800170812434715), (210140390043058150607, 774054389860542161522), (125068626436818362724, 461149333913149223983), (197801222612022213982, 742638520629522638608), (257437348158558115547, 1014506554103252054575), (577545016457645186990, 1804297538077883991191)]),
  (59, []),
  (379, []),
  (17, []),
  (2894, [(118826572552976056730, 426049780703272043970), (141898668491689809055, 575845669455433458806), (173333554033155975031, 626035994292830699409), (574958165643690306655, 2553373469108372535045), (675541183271425676690, 2230013300029576235038), (158354074498315651190, 524817871931675643285), (104171375078555941809, 333811905099095029045), (395139403247851856468, 1322216344887897534753), (118555943017135603754, 377369485576718837469), (161220100768975532571, 664964529125304873582)]),
  (563, []),
  (37, []),
  (839, []),
  (223, []),
  (1667, []),
  (73, [(156583128197156180543, 510792669159657313869), (357074455838597587989, 1359251067822158837461), (475335451236793836231, 1688332094493445547499), (337415001787276713819, 1114905373534443606177), (93890177912634682724, 305479829337040553734), (990577349729062771406, 3783342794506243295010), (146692452354214378642, 483317856943776716521), (162432856299382656372, 516853598660286640902), (99558630824184654667, 428718058165166097704), (108197631852493907407, 406983267036064028279)]),
  (23, []),
  (2906, [(219833211679432725772, 754333864238202355023), (97403344190958761988, 339508753403109145307), (130654611077059983708, 569854429223269702427), (1027736524110489404205, 3551442652779591526639), (1651652979708584919498, 5706237634165174174091), (210335780473157446490, 632665009553373239194), (269721963988827547195, 881957973068243465195), (104768941897441796778, 363069617000128467315), (1000258270578232943815, 3462475873608489466678), (151806644627127760246, 553813499081554388090)]),
  (47, []),
  (1093, []),
  (43, []),
  (2810, [(441897067944823867520, 1387022872239117646092), (217753191983888502300, 735584364056398406535), (851701171475899029481, 3228064023974700384788), (161244398496091159249, 589249441538594406390), (136566673284942836125, 470914505804024031271), (103022150103322250875, 359700269325026647590), (90219401880518637294, 305352781517936396804), (126514909594422175756, 411253134789662941740), (690683348464525606823, 2452763299313319778584), (83447258973545816884, 275149624109235203567)]),
  (541, [])]
private def cert11_450 : List Row := [
  (647, []),
  (31, []),
  (17, []),
  (1601, []),
  (1024, [(148161567842960617740, 518122501967648765858), (73010922012470027155, 258324697241352754454), (61315605042824473104, 206724157343865403582), (101967900612837248425, 344179598072503429368), (71489948347298107774, 228934168562744647481), (201468137820821362159, 607606867552480328813), (264507697479944327707, 852708589980985578406), (784305396900519950639, 3084803881816847726452), (294901439794038626785, 977128167234745852569), (107843628780048819964, 376008261494830563944)]),
  (53, []),
  (1786, [(252695233394887758796, 864452331251641973187), (61355846632732516283, 237999932115118174846), (273462423974277982637, 921055185578078149446), (100364149012243637910, 333894181311677722625), (1637636292363739078974, 5418367295945223719740), (77320585578840608661, 281094087042245526132), (83921499746619479762, 335457090615812256844), (60825121576334845306, 230332620819450452013), (497935885507923281215, 1821679386630699221375), (157347483672897257984, 484486338870711973649)]),
  (1579, []),
  (1049, []),
  (7, []),
  (5, []),
  (173, []),
  (107, []),
  (773, []),
  (79, []),
  (307, []),
  (23, []),
  (127, []),
  (2889, [(88502586869823866533, 356953415626680040854), (75847996873263193781, 293326406369406083976), (73921290479530305433, 253421680323725851634), (82163704880401630322, 267227631308532507373), (90919080126426153360, 293046370291237968573), (106998584913224988483, 446178431642804919917), (79879485627911106197, 310551533011853398995), (97344939030709448069, 417958005451383464112), (102678968976656827000, 352750300055092291586), (65267353550705702730, 227445630792548754769)]),
  (89, []),
  (67, []),
  (751, []),
  (73, []),
  (71, []),
  (1414, [(61265865975208263984, 237767835704953704233), (79630865747621429616, 256571800931776417292), (379125003035127311679, 1282091665388233926115), (65125389373327411826, 233222718256806777225), (55695959190652799356, 198753593157827407830), (161787597368679315799, 690915864005992129569), (52150254879197868502, 228212379883765707903), (41244505356016849283, 145428726796307434736), (60214448488224552887, 239575492579473343429), (66880293826102108380, 236172456094506507789)]),
  (37, []),
  (983, []),
  (113, []),
  (1226, [(61235482841996180339, 207284948374863241345), (54088881951650719078, 212899650519674166375), (170670211803790975438, 623454113177716959248), (119901508150995180476, 427224221102067626981), (48206907995537613833, 203011010442144929262), (116394966981479224557, 432912076235913846574), (95828294620125082406, 333631193893519613286), (63042209212061960841, 224849935705008082654), (64338702585596291625, 254307032270150803353), (340557279036927392916, 1056726143481851944497)]),
  (3, [])]
private def cert11_480 : List Row := [
  (83, []),
  (1447, []),
  (31, []),
  (359, []),
  (2368, [(117664080999384376794, 463014885816452969218), (103229925354077627029, 317290641063577439789), (50781409723756523549, 217211215080360968845), (43332280476950945550, 147785457614924213169), (74152596234274035309, 261707822120820764727), (67345404107192370123, 228758454745297545287), (69888634383298893486, 231753998350268572593), (72081330919859909131, 239959747716610905552), (51990692677646386604, 215703194956212548644), (59197196005379444374, 257975840358257278657)]),
  (19, []),
  (167, []),
  (101, []),
  (313, []),
  (61, []),
  (43, []),
  (29, []),
  (59, []),
  (1381, []),
  (131, []),
  (137, []),
  (2541, [(111328825210249151854, 353253555180319513867), (45945143255068148535, 178731433413787149066), (43726826070367482541, 187401303486342124331), (72872613185281901387, 237848091845319775721), (45970960674351960492, 185834021532765568950), (38725113975881265174, 126662430318623082886), (50628021001257597998, 171655696487314062812), (63037904361683548687, 218890914931324278965), (35254248336193601685, 112957485659384969418), (50244310081260930871, 169817216030694617992)]),
  (151, []),
  (1085, [(74698896545311982677, 311817008886105736396), (72720962322449724508, 260131270677423819102), (39314628371878942841, 124660733382204751908), (209039071438205673615, 630565759665490566408), (28660703239382536820, 106155724126537865416), (53250417293859768745, 180327266470880091034), (44882733818563933357, 135972831074574660620), (50732882370096792984, 197691996895143230559), (22846334420356724154, 90819270265752842772), (199186602332807996817, 669362346253917809891)]),
  (337, []),
  (179, []),
  (191, []),
  (56, [(84537480882704087878, 275246343661726939976), (39499028846046392446, 138321282651564801603), (28088627077372175677, 107899999683389117599), (35802703351977058274, 135661840421653182987), (243390731791917121095, 926579499512050601815), (24039444708068595943, 89820113937417963435), (51714410538970684904, 193554178311473552619), (41751027255969133934, 144106597683923837695), (36454205806440306604, 132990586286872743823), (640902556586681045870, 2041063281108439514046)]),
  (17, []),
  (139, []),
  (263, []),
  (97, []),
  (163, []),
  (53, []),
  (431, [])]
private def cert11_510 : List Row := [
  (103, []),
  (641, []),
  (37, []),
  (41, []),
  (1055, [(34681990537233868879, 113117904908657323876), (24500527677582222169, 103190210798934374059), (48185596306927212983, 207750507830951186850), (97045646521782101039, 418684103080332485134), (19216627505877486763, 63660459661846958176), (53043296961409499076, 178989131522109008368), (23785937705392871591, 72877212413073129858), (24685069649641872799, 83659309963325009082), (47896859778732206347, 150282471070651399702), (56838916008287773955, 218487557698989248418)]),
  (7, []),
  (193, []),
  (1249, []),
  (829, []),
  (619, []),
  (29, []),
  (409, []),
  (349, []),
  (19, []),
  (269, []),
  (241, []),
  (952, [(331388249329298593752, 1375281641755265447597), (16748213923125911204, 53562957091337186495), (27322050371897908819, 90688335117191934572), (168717763532704737124, 685871147400208329738), (39674881726813152088, 164815332861059262259), (21733960009164081601, 67910498671280607834), (38280266566003128243, 128276077438263481975), (909212980043309136822, 2952668189025413628165), (35018435813215434655, 115582957658720686550), (29909432518357842394, 123062186760124857277)]),
  (199, []),
  (2233, [(16411251417847922297, 67079038787845488306), (21355920586487524708, 83898307575377708951), (42283750849681110358, 154838267000550884171), (17025340866513916245, 56402529554941660851), (16657454004502113404, 58203510107103372066), (238156174140116742711, 962724581058611326096), (18614216464008719970, 60220325028794187825), (17597343781252471122, 65269809285916291848), (56560253245641065730, 237739582225167972527), (21126910680035542081, 83727623812829104177)]),
  (13, []),
  (157, []),
  (293, []),
  (919, [(26467347700495363031, 98797355057845470582), (26392165728988708926, 93706756932414703610), (29064219682466803917, 92915936899928737400), (14522186574520296396, 50256353795710410758), (13549715010310061839, 58696404299640905884), (64213516648796499657, 201083323804526861100), (36981028336805883169, 141520885305828968963), (19604567087246025263, 70541280209658914352), (17138413251678077475, 57156147386412313853), (22780995399500788572, 72430499088324452704)]),
  (43, []),
  (1503, [(13389483899509755802, 42089001681411618993), (15948924779954561510, 59684545712805021237), (32992328419502078745, 100270851739224716531), (77220374113914070493, 303327610835373511244), (131444683428458379832, 441492308506923463562), (94846753915852584301, 300399149537125732209), (14293706294385365099, 59088947023583670253), (13184009010357498294, 49002161633121683656), (57132434943839852528, 178126361815024633144), (31454446329573427739, 115457954874861539380)]),
  (23, []),
  (109, []),
  (67, []),
  (1337, [(55750358880679497738, 235076824963653859628), (9778733934814850362, 33202596525726533346), (16319085968124595016, 54579700227278865531), (7852934668132844972, 34496269885256215515), (16650415020817822574, 58996088132936742602), (12657451455802462389, 46555437769150826091), (36306407957347325287, 143034193673595540536), (17310677450261761193, 59380516775917678500), (33713980342991114219, 116168450136451242250), (16944631772505823815, 62449594757157449455)]),
  (47, [])]
private def cert11_540 : List Row := [
  (449, []),
  (1117, []),
  (19, []),
  (79, []),
  (71, []),
  (73, []),
  (2118, [(14192126650350688399, 48389426133288997942), (8555844282704051518, 32990590602284531561), (18367480733952448414, 73180691875217562102), (10294259097807217107, 39812688365755659282), (17808458216143707823, 57998205770589265170), (7004187591265083313, 29257942761494786996), (16496152618969529390, 66074673536184678411), (45602511258660512412, 156728476833527039903), (10738997902536046442, 37849126445566663776), (167621439028725962377, 670601597361465137822)]),
  (271, []),
  (719, []),
  (37, []),
  (61, []),
  (59, []),
  (1089, [(8024071138347183774, 32407832875821201156), (6649050483650181497, 28374055482839707106), (11844541771428754333, 39758563039514932875), (22585542280858821539, 71572571937352863327), (12819900644757227461, 46491590682547987679), (8568206172002737159, 32681167883013413509), (6547546037358059839, 25688572848537729504), (13695381741794463159, 53016316472762660038), (75812297049612291772, 231009402002214055717), (11010298917120427875, 38123068204426071987)]),
  (1051, []),
  (41, []),
  (13, []),
  (647, [(4409055362350804362, 18738980713860258443), (8379186997286188878, 30674024053485130918), (10488878268625862509, 33673815329838882747), (6816672348482414926, 25552030257169280326), (9797852691718931163, 30900217066807430104), (12852453238289136164, 39110513219296634987), (10208991228879688165, 39272021699491021556), (18629360148590078345, 65067392605883080632), (16832832506875429932, 61804873296684443317), (42529130908431868597, 140788189322100107390)]),
  (7, []),
  (89, []),
  (509, []),
  (5, []),
  (53, []),
  (886, [(42376118773219409299, 150515688293029561428), (7164474741351991411, 24893022303159693709), (12159129395801326730, 42696065946475757983), (8442360223369653071, 30282867506972415231), (9339709897287666920, 35968720424856219819), (13149203228275308295, 42776095519016299440), (7874686619757601497, 28184073044307844363), (9361720716317882829, 39873273552030271157), (7906216451310898912, 28454739653632707327), (5531799525662704752, 21974566167076687315)]),
  (83, []),
  (283, []),
  (197, []),
  (653, []),
  (487, []),
  (149, []),
  (107, [])]
private def cert11_570 : List Row := [
  (383, []),
  (17, []),
  (631, []),
  (941, []),
  (1838, [(5186621636186510816, 20104853730450649380), (5845670982101135843, 20741789001560168376), (4188830555630227684, 14533307615955327853), (4936747084252122541, 17010135067563823533), (7165678549486042466, 24565068302372437712), (3989197199611121739, 12935406275405870079), (9356919186719130524, 28504854002540900550), (4537471741754234658, 16535341585086745299), (103750653004288520518, 388971460585708209030), (8259833191929971817, 27962065115589400532)]),
  (31, []),
  (43, []),
  (919, []),
  (29, []),
  (227, []),
  (19, []),
  (23, []),
  (367, [(4477544345844383289, 15263751663380986312), (3063373490325462079, 9553479211955100385), (6518747753234823564, 23891833398747310956), (2026670891198353499, 8540982497672787531), (4213508452824298626, 13571658826036948863), (6274245209599204904, 20761461954139360577), (9344788199249745201, 33739123369305908934), (25933942043011176462, 88209525210433039639), (7014114129752089330, 24975713287880320207), (4131082732945771520, 15170735631476399378)]),
  (443, []),
  (587, []),
  (7, []),
  (47, []),
  (3, []),
  (101, []),
  (853, []),
  (113, []),
  (421, []),
  (239, []),
  (277, []),
  (127, []),
  (41, []),
  (181, []),
  (809, []),
  (1522, [(2181938369647958607, 7801107755716269672), (1421072859748535520, 4911725208911698884), (2142864716393909195, 7105908192143298027), (2088460144232738354, 6951748661251092486), (2891057533858614995, 10372090510735334450), (1890489918096548733, 5954548809934282991), (3412584090632646946, 14141401206814600641), (7780029302022298172, 32762843050018567259), (4331815668042844097, 14781587525526355630), (4305093909393116837, 17174750788837275922)]),
  (19, [])]
private def cert11_600 : List Row := [
  (317, []),
  (787, []),
  (521, []),
  (97, []),
  (67, []),
  (17, []),
  (31, []),
  (29, []),
  (499, []),
  (743, []),
  (59, []),
  (61, []),
  (131, [(1396312392715089630, 5487300258114004167), (1345256542542609271, 4277653084362613728), (1009412509824838977, 4300181539379936872), (897554954356436541, 3197645802346775831), (887467605922077870, 2989775368560521786), (1636234974447943094, 6437733363889262564), (2376288613072824174, 9453029027282501521), (1236672674083676440, 4598618989239332869), (5735597656193794689, 21934433815131172985), (1066028107715633055, 3569786960420107977)]),
  (103, []),
  (53, []),
  (71, []),
  (992, [(739267310166137319, 3352538451948472725), (2590162207443708300, 9289237588724818297), (2959220203867435169, 11721848113259807404), (4856013520849350431, 15852092494511667070), (1152927394244778350, 4569101755335610189), (2131107187987808457, 9192035896753935260), (5612583225983742128, 17557737816423918031), (1470820910655332772, 5753905581258827484), (1270000612665059461, 4171198100701112652), (10119532629979599502, 34543871557091327267)]),
  (233, []),
  (73, []),
  (43, []),
  (13, []),
  (677, []),
  (79, []),
  (37, []),
  (925, [(827237834109246403, 3372645011833011045), (736368781534291732, 2406728152215470310), (1544958032650470027, 5019809527038935037), (1110174749945467202, 4956648906905585554), (1647332052946383064, 5252212577985880242), (559132552601045989, 1917306419021632402), (597677528614142763995, 2585539317863763138374), (672632130940614921, 2825917230084107386), (910043032478646665, 3564727569028258505), (499563728350500770, 2087349087267868796)]),
  (131, []),
  (433, []),
  (23, []),
  (135, [(621324483791012178, 2519394340058263212), (744276682341187796, 2988120109273053544), (2363562814073934322, 7628494290256459491), (14201839805840229500, 47649566401657042123), (861599611734899728, 2692715926933158085), (510786652251352016, 1743984669987290977), (573868335319579298, 2042699334082657856), (397062590182791183, 1704070881105920943), (441290125099516660, 1608135268126283008), (1525983256017044620, 6198210257857535289)]),
  (211, [])]
private def cert11_630 : List Row := [
  (251, []),
  (311, []),
  (137, []),
  (47, []),
  (173, []),
  (5, []),
  (41, []),
  (31, []),
  (389, []),
  (17, []),
  (229, []),
  (7, []),
  (848, [(280905013599595835, 1159460481067503394), (203127050775310223, 750739049312161430), (444060837402664559, 1628127888607964521), (254713982231481937, 994848924509692197), (295588026549015048, 1123567222433984728), (556718610493527993, 2110540593210002632), (368355749346256132, 1397864347324763914), (588454812553745644, 1804147289716578965), (423453868350626709, 1541361854176056166), (582410429718513382, 2032020252426318551)]),
  (139, []),
  (367, []),
  (109, []),
  (83, []),
  (89, []),
  (151, []),
  (523, []),
  (23, []),
  (2, []),
  (122, [(480966682617101458, 1526590232217190744), (160330055005909137, 534604674669671518), (139920398005702977, 566889431943981002), (294599954927066959, 1061560871540829489), (125451246362336136, 430947909639587249), (1819358173190856220, 6892795449714399807), (338872581698628684, 1498011518032384973), (233879328918979979, 1007286419786132381), (259004625115405733, 856032638676004571), (454876390591163033, 1966027761806738553)]),
  (167, []),
  (118, [(168594928534305592, 571605288326012210), (125392167515418960, 496865449439283908), (1121501850669562267, 3471988649668292546), (159851935252356867, 498836453645433276), (315087835276615223, 1002820100087412139), (110752626266307633, 466332716106600763), (336954163078637768, 1284030168972378124), (153802625096958172, 562323895284641155), (819763655266764815, 2794258032116254265), (169391913763833073, 610644916551680003)]),
  (7, []),
  (19, []),
  (479, []),
  (215, [(260590856937660091, 991053076851934342), (175078907557099945, 607406069788906058), (126567724348005983, 461342079478591278), (136323277090977704, 425647198901328718), (125231303741718815, 399107640941699951), (553737329898295211, 2009932022636701417), (128507417104459399, 529013603074035485), (117956534405694209, 397926391070571256), (91588530274671173, 305865596821562914), (132694815758530599, 450069549953893618)]),
  (13, [])]
private def cert11_660 : List Row := [
  (37, []),
  (457, []),
  (43, []),
  (223, []),
  (171, [(8151517453389431168, 34597300016023728552), (153112681312821961, 670359008838322518), (62476851801370724, 277359879824303775), (67210691627709968, 246901219338412886), (74108972903718926, 300952716366882744), (167899503507466260, 536097374198108690), (263123052969481008, 907874533933684576), (166183803594726451, 503587459030280603), (90275073566986503, 294931784315231278), (42543264695756781, 187336952104029914)]),
  (29, []),
  (793, [(49561073665484629, 206142970964354436), (71045114167769498, 307958476735026499), (95442265435266818, 328560290886245484), (75149125905623856, 306270824694997192), (100716903901090648, 317581302597871603), (59313052447075919, 192757492036012286), (144175511470132627, 501641034303301831), (67453517621096842, 241486225494910072), (136465565302308291, 592815064848202802), (165229220942922722, 726994918319764184)]),
  (53, []),
  (31, []),
  (59, []),
  (163, []),
  (67, []),
  (61, []),
  (23, []),
  (257, []),
  (19, []),
  (107, []),
  (41, []),
  (662, [(31934720957249013, 104251632146080852), (33599038540032350, 136242285003824006), (49640770595461048, 166748764923845767), (28089994898070429, 90945872353105541), (103327415312787337, 367896119537519748), (25306201005991469, 106944019607484261), (29260943923972871, 114865673535952362), (20352251414178737, 72049406029944951), (27186018545857810, 105297076580567034), (57854026057783104, 208691424609456562)]),
  (179, []),
  (47, []),
  (347, []),
  (651, [(29842418714625479, 125567525410094532), (127297297109598294, 460904784759016671), (42000370997708836, 169839073339792025), (19606519650198323, 60967526601809388), (25136453723377698, 81482207922433771), (23707739032491868, 75084937039592166), (21350488423653335, 81355697034420969), (13069892764064922, 45340494364716678), (18357384828435607, 73225052051114112), (33074855528963882, 127297004161154843)]),
  (7, []),
  (634, [(13636182523277726, 53302580998098411), (13456598883836986, 51080019746822338), (14185641067196400, 52825600212003797), (38213357370201784, 150891419348144430), (16519084648449832, 54059942125470209), (40594410353456386, 127075998786766009), (13903873820306064, 51230967555372690), (140793233872944076, 460789956046706899), (30555931955354455, 104479409497948381), (37020802670787972, 142752908196673277)]),
  (13, []),
  (71, []),
  (157, []),
  (31, [(6653446553076135, 27030191097983304), (25631087461987236, 95014523279802564), (80230468172496567, 353941053658844588), (15560102386904721, 58043340872810691), (17110681086321880, 59124198743531247), (46953554379101396, 148426651524522064), (13245241349465844, 47407262210180872), (9057917129028566, 29790191063841484), (8532296466575964, 30339252457980091), (254865205734492181, 920716271888470117)]),
  (101, [])]
private def cert11_690 : List Row := [
  (17, []),
  (73, []),
  (191, []),
  (281, []),
  (29, []),
  (5, []),
  (23, []),
  (37, []),
  (13, []),
  (31, []),
  (97, []),
  (79, []),
  (158, [(2726204793732814, 8260442583710170), (2616500709550796, 11332532989364234), (2574694466574758, 9780664372764009), (2160103664186786, 8680383172825292), (2133017138316169, 7762508029246505), (2131186632285470, 8686084801012306), (2889678726107886, 8928862030658678), (13817869360706318, 55305236163587089), (4844778476831463, 18060375363491360), (2709158426347295, 10536197140236007)]),
  (113, []),
  (7, []),
  (43, []),
  (334, [(2273666319945512, 7870337180023444), (26279322918298378, 100049227678708107), (4975826649019592, 21512049329222012), (13079375741245811, 42562594520313545), (6386210955040832, 23878375663733026), (994186744994587, 3818671441792725), (1339747796521342, 4256848953527868), (927979542517188, 3541029850183096), (1475609750922757, 5343849884394510), (15214688797525843, 52803338131083091)]),
  (17, []),
  (290, [(818459657392810, 3185069588693823), (1085957852945591, 3302251796343150), (1640158924159349, 6511696196858633), (2250017308462166, 7090158132678100), (8310162017499368, 35118157919319396), (688423687589411, 2374938812020729), (826319168480876, 2592911362533813), (846884058647188, 2626526326547951), (1478707244521786, 4671981470710918), (5724439936821963, 22126996225784554)]),
  (193, []),
  (5, []),
  (13, []),
  (140, [(520899406286542, 2211975384485240), (919090005965386, 2891430367518991), (472586787887888, 1914600278092792), (835689243158241, 2671603308804197), (390085277830073, 1595108095741674), (691007990815596, 2243356747285978), (349168705963319, 1359654255917322), (621974102332124, 2147620184750971), (1305693341121825, 4717399530140241), (678883252200645, 2700944778763925)]),
  (19, []),
  (270, [(1849660895458759, 8064605663382619), (2184707596216973, 8724561264339586), (247520096911179, 842538213034847), (342691254504152, 1243983332083460), (1199520678663295, 4069316853438115), (249608360960441, 966001531310836), (265068539010599, 1047519713824264), (3208442109452003, 10487155828835718), (270771368168561, 863760021813232), (599338037629549, 2262655700388209)]),
  (5, []),
  (103, []),
  (149, []),
  (41, []),
  (23, [])]
private def cert11_720 : List Row := [
  (53, []),
  (127, []),
  (3, []),
  (29, []),
  (17, []),
  (7, []),
  (125, [(66311031508191, 220840738713958), (43054217257299, 140737222445987), (17325049971518, 65066234779362), (57053963031637, 194078774341344), (39074150865202, 143331215704015), (17433763547485, 55460442729973), (20124784206492, 64635752734539), (109636942968386, 408680401626377), (22793173775403, 81337876546311), (13753093276464, 56084471624704)]),
  (47, []),
  (59, []),
  (83, []),
  (31, []),
  (3, []),
  (19, []),
  (61, []),
  (37, []),
  (5, []),
  (64, [(193833744857, 807706552582), (194642874568, 670824583457), (497776330143, 1639776718582), (1637914323233, 6568617148151), (312611525415, 1271704742933), (224650088647, 821192152968), (1426361929975, 4858564981887), (226551833886, 938671151342), (1598429134717, 5651536883966), (298358154417, 1174513729059)]),
  (13, []),
  (64, [(67454217927, 206418129660), (85209793033, 271175774369), (44962747738, 165187370204), (58190469275, 182608471463), (48999985287, 197619821835), (409023066728, 1280572037180), (77368163146, 270107120997), (75923622774, 301616189788), (319930595466, 1170614950194), (54897275486, 198988691162)]),
  (7, []),
  (5, []),
  (17, []),
  (2, [(184069169, 591811084), (125195635, 469678421), (130807415, 479239346), (858898870, 2787651499), (215758970, 661835604), (393414545, 1265574745), (999402999, 4342833135), (131396373, 483202845), (8003354434, 33076231701), (222222850, 806492574)]),
  (3, [])]
private def cert11 : List Row := cert11_0 ++ cert11_30 ++ cert11_60 ++ cert11_90 ++ cert11_120 ++ cert11_150 ++ cert11_180 ++ cert11_210 ++ cert11_240 ++ cert11_270 ++ cert11_300 ++ cert11_330 ++ cert11_360 ++ cert11_390 ++ cert11_420 ++ cert11_450 ++ cert11_480 ++ cert11_510 ++ cert11_540 ++ cert11_570 ++ cert11_600 ++ cert11_630 ++ cert11_660 ++ cert11_690 ++ cert11_720
private theorem cert11_ok : rowsOK 11 744 cert11 = true := by decide +kernel
private def cert13_0 : List Row := [
  (8, [(141539962577109772785775132, 589403125571829121750910580), (178099937303108470679864902, 666140459161395946448717027), (156319003409723335255050839, 657118810493020738790352455), (126695268071939812729616998, 465414264425353909156131195), (126153404660650689765535139, 443490162212654901450874311), (152570098101190848109053888, 480292792030721689756191217), (120525822803736742521448525, 396054561731821621777844090), (267049643381730449059708035, 970484909360620518325446906), (148911605311540643296393544, 615213195406953437266704574), (463632280468471468865889773, 1483710439346698969968974613), (113436059761762028671728039, 404922263422386026566577396), (144867154697695642472267273, 496179428718506568603938996)]),
  (47, []),
  (71, []),
  (1019, []),
  (2713, []),
  (239, []),
  (61, []),
  (5, []),
  (5394, [(231859651197210752104702760, 971974960246807117354872409), (149854771597711037831024059, 586760461590522912620895775), (151475473786106315904001161, 533841010210755521013714248), (552581989110933618718865617, 1924743619100532696404424106), (142570198086972610280989575, 599150466828715930483695921), (138350376395005624723514512, 530565227417766320427069518), (133000384459852006725666423, 490257754695340041300173335), (1777613801198881660095473030, 6341317539374661249278495878), (84070572731505398255042300, 327242322679264010874363589), (113233452340489511631719171, 481354709837247850534520953), (114270563461563772914461996, 366720074084558452143802429), (122851131347102121658562299, 479798229399762983476894596)]),
  (367, []),
  (2687, []),
  (503, []),
  (1607, []),
  (191, []),
  (5509, [(216747192297698043646582163, 689655412680584323650900307), (170895155604955143459206437, 565942216259692685961561576), (95091498730910541474470940, 317203306578127498958450660), (693731885586560748776886148, 2734451486476423083362773178), (139178513555783841791408306, 557350587126385456077992788), (98261731028005183375838118, 359229305802765953865509991), (203399992604391178429691235, 684565204405324667398451225), (6606154813887495122694512177, 20856864508063242957895112294), (108721637565694108418268039, 410302098379901521405162792), (313706701038784565383955969, 1114061916415485856111786048), (1145199749442462324190399216, 4075708210328725432462461603), (116854463782663864632333896, 399104959755758108767894920)]),
  (1999, []),
  (887, []),
  (797, []),
  (109, []),
  (331, []),
  (103, []),
  (107, []),
  (31, []),
  (1973, []),
  (2703, [(291052127498440417485642642, 1143830891799552722808396973), (57651333490994662296266693, 245201554928959482618782681), (211841555488170242036663335, 671691979621462881031109697), (114260966118691115949733964, 349885571149491918804117406), (2614728456065591502436213427, 8110075081242897630206679318), (516243397805083374711138917, 1942874414536114680649005444), (131585565207667197824468229, 502185825029542883275114025), (100508268338090772383879019, 344171252208990197300080227), (91927581196538780126989763, 375429021093806392509288164), (83771628848829143025433719, 262066957286432445774665882), (176144483538601448479982301, 725553255612223426274329221), (953412223856839715327041922, 3125294190457573002109375204)]),
  (23, []),
  (1873, [(87015583911567255867227806, 344455219708603445281112811), (305069590679756374029711275, 991138421607973829639889805), (1041398997808707576119707013, 3340539243719809748328176609), (65758095503293734027793973, 283984281254138770388466385), (101885388302597595308287815, 332880148245891929418845190), (195999335239126677558237156, 671098049524604306609790658), (136165690303157172275361744, 572743589200852181346765126), (104104294262126864014872339, 323846320005819602387046859), (285168512305573637807329294, 881361995100109841807533374), (68501796807836123840971841, 303130769019666122791062300), (128004678051441540827834581, 425119092198779577619451816), (323689080617763316757681292, 1391043538125427736957336324)]),
  (7, []),
  (2609, []),
  (3907, [])]
private def cert13_30 : List Row := [
  (269, []),
  (59, []),
  (311, []),
  (3881, []),
  (41, []),
  (967, []),
  (2889, [(99727283930154623521249664, 311445827985613843011167868), (113997400329763233380332942, 459078085390376231963910168), (142937043493786554556663848, 475247308950041250336240103), (882283103492782662220152850, 2763185345311757340265774115), (176836605872415738572300038, 635864786145334116084380345), (91539454286728427662236277, 303687137888348656044736337), (149089715428442747302522292, 577348174607661000183548767), (165205640465881019135336260, 535358732783968963012225957), (109672194586543322242918410, 347723255834772936994422137), (75882841475538024076921182, 301578492493232114195305353), (222431767378625512465603769, 671766790799918927784705045), (128178106808047905656943342, 469757088848239451689845920)]),
  (257, []),
  (179, []),
  (113, []),
  (2557, []),
  (547, []),
  (139, []),
  (53, []),
  (401, []),
  (3803, []),
  (2531, []),
  (379, []),
  (47, []),
  (1259, []),
  (1961, [(128761633656887938300115531, 410970999856835349409830992), (98349845855593743624145284, 389055088899098352759300993), (53372037985693752757404966, 183806321212648405839648304), (282651717550923505950699205, 1024632592549923768664749093), (144003797131276537626936926, 462431797120347521917014947), (540446488370809114057414086, 2108107084334554838901579289), (201612141381244430325472820, 655939784818180270545624735), (60237701964398068102096850, 225011288670252396172045582), (69571644275569789117944697, 230748601152794184836804395), (176105773923079780966065513, 653287167238847856430660243), (68849003603384961299274020, 229782747555358567686025188), (70053480637743682876778567, 234791411605937930920239540)]),
  (941, []),
  (167, []),
  (31, []),
  (1709, [(106069158074752784924114685, 425837026251352140040826123), (164356044334874285182379157, 513768350664831290759780894), (1942417796684493662352932726, 6043206190032408590289550715), (79087201395239337019798194, 242242420647911457147347488), (363662659972535070252009409, 1298501268352961097330448593), (108371898706878657926946568, 334391052524073755490565000), (206069212780583177945622121, 685752301348596493783519480), (50041496297973726311764424, 195670031645352753089344508), (981986707138709808688619820, 3992305163435050113304875468), (213682103781165151725707844, 647183839565097994124042845), (56895686074604677473702879, 225529431975504839117455094), (68855196971049561766079976, 221860214226112110467832442)]),
  (89, []),
  (439, []),
  (149, []),
  (67, []),
  (29, [])]
private def cert13_60 : List Row := [
  (3967, [(70626072373640271337975302, 227159717678218612556960290), (82898383448897361539649973, 287123316027677446353140999), (140485885514257267520884777, 463011703329558180850636389), (366066232248581424705513129, 1347501197122378821970911928), (74038908505010626287713860, 235569917027661883056243814), (167343341940329012500394930, 693708804488564738557663412), (66317254547462970679792921, 261731784257827943766691809), (539896918338249775197999582, 1927840356737608090343182574), (192276298319469346096218163, 623325934116178444227823200), (55707953610813151236890630, 176824689025453322735053746), (216879044393821034120859384, 742053680166362733614820739), (117291158630681965173914073, 434070435474636576468942549)]),
  (137, []),
  (211, []),
  (97, []),
  (223, []),
  (3673, []),
  (1219, [(60249531494084185661044957, 256876156928220456053684694), (69619148722912656353346449, 232853733471776073020041971), (231264208589305182612024803, 719240210222848184606103230), (74443236630268613314153249, 263198460270032050751335108), (59694387403333695084081568, 203529334809234759041211313), (1114071980070836388182690170, 4303007320608372911985662959), (48578723955626662407773579, 154179284133667107612186529), (56085410612317509394271221, 220271494396790471466640690), (1334401294541469065312793597, 4232227045291618536152889869), (41816610218003910803593974, 177603742383075802284252606), (93071838600815202807166464, 377281935435134768624574493), (150871262078104268709738855, 501231877953358174302780415)]),
  (61, []),
  (1573, [(128897732503234369186518245, 450877567532989174350326016), (80698695264472424492549101, 264266628889564195871179456), (177644179699013972771633888, 655095343760178519374123177), (63113596241874239955202545, 237913286218257572119503443), (1128139591300183418845682482, 3513878441995486174577044159), (105031078508098192353970594, 362226529505414198500592154), (99922614675094972869717707, 307505079382542234956516045), (50142381139942793778603364, 175461216180973199436231956), (65287715705664051838045482, 241449649548677698515377265), (43449299813590516472713285, 143828135696912881482218141), (75965835671600085883610952, 315297137955156858184326849), (40613546045338917916711816, 158786283886535468846693079)]),
  (521, []),
  (809, []),
  (79, []),
  (1451, []),
  (71, []),
  (2256, [(156402047301252251840729497, 505609025639121356303293119), (390290962076447066008877602, 1530354785114345965358353529), (66678863392360763718522307, 265628045009453660137382408), (154597691030808466297353268, 682422487860237805411399006), (98942225922373324194211409, 327831605507097183807055261), (52786317240623531664869314, 215222034668573578198550301), (83237524132785228318004564, 267381333701509790275215425), (285615002516811715191431835, 1019929361648919670604790486), (66385014929635451909541586, 213966383967079854283483251), (54230225536709594921336477, 189325395538703288720894994), (453403923454701755179152272, 1487890665351923720966918819), (131709308120971169623884016, 428921356517460269853748031)]),
  (41, []),
  (7, []),
  (719, []),
  (3569, [(565195901598289596462677580, 2006356774257206914705166304), (34676753629659387701110658, 149582556202506328212207744), (70376501226531210521594152, 300824502442788630143882058), (110357485344959171400397252, 464916448517957801450217651), (48180191413062078589849545, 157884908321335244737963389), (41596965826494722671213920, 159099932090695325151624838), (325930190269857613845113481, 1119848866752699120309280642), (618798402101038554773849702, 2412414804706247436483334717), (41762014611944888497255572, 143119557414804787911624698), (110134534112648486769650266, 368877395267689093702988509), (113187375664832153135038011, 364981575311021480107875706), (68195146339869296057887397, 207618709176428116026194675)]),
  (199, []),
  (1350, [(39069539870786359669341048, 168807200978247498424941110), (55438575023163055650102397, 177496358390750409584113872), (41542336862217507829244077, 150971211849170261084982743), (206537824846127292075109017, 848059761066682335795898269), (45810155103265967901194557, 170835877216360140976070450), (43928053447856778761531412, 172105181659590215718867990), (65110144216575801324471672, 266258267057900430481380760), (96670986296305654189940744, 319332743280988474044476016), (138285276786089294486383090, 450281359697554900744382547), (206535313851480399705644529, 737804962067130052394528559), (58253531616968920107931299, 253768190940129157912656690), (7102174233783865543673496809, 24685104566982146553496714585)]),
  (83, []),
  (19, []),
  (127, []),
  (229, []),
  (1181, []),
  (643, []),
  (353, []),
  (29, []),
  (3517, [])]
private def cert13_90 : List Row := [
  (59, []),
  (73, []),
  (1399, []),
  (3491, []),
  (101, []),
  (47, []),
  (131, []),
  (11, []),
  (1747, [(84476348648216443004901124, 295868791263145343657696378), (278540098907676340931625739, 1013381040390386664452674729), (92244943385321510686656390, 394662700512880449949988560), (60069024451350643015062540, 237018964023721950028507273), (37644229013972406819366937, 118769857173193346532439264), (79530114603954523356929347, 309427165407882283472877895), (58403660770646026056547358, 196546519554179914397084805), (134710316652955585850306019, 512850334296050862510708161), (36917576551162640771565325, 124527423714740696849379601), (104089103003128409582424632, 461617640779444733709668699), (138853174048452913719867701, 498392271772936369340654304), (111259396280510068262784223, 363240691455947997313784237)]),
  (863, []),
  (2297, []),
  (181, []),
  (1373, []),
  (571, []),
  (977, []),
  (3413, []),
  (757, []),
  (17, []),
  (617, []),
  (1129, []),
  (5653, [(168912836453940024711490260, 686005034575868242594244559), (126212070232570117568206889, 383777085660071427404622237), (28029808498878635096570056, 111675655209845360401481127), (132505559741121271121803479, 438315826950615505035220887), (40382239621127769175320546, 167514692408689771296867261), (99479553702592625332563625, 301530751855818106585846333), (39017276117771594653236590, 147060610476307722425833542), (110824633329120250116210056, 422167934253256094461315770), (181362454198957225485341055, 695242503654697706074249048), (76688811584392225622279102, 265579041632997090109420594), (40034370826826709078715857, 125989704702970273695700755), (30145445128673982961842786, 107763763469366992444558684)]),
  (241, []),
  (449, []),
  (3361, []),
  (1208, [(24639154816152708118485805, 100357983167562456845242122), (25183936537925468971771126, 110611342968184369718454679), (329622480591630213789919773, 1221682252675649157973184413), (55304813306315937404129830, 215598682605317127248367913), (29938134216282230002748610, 129003690593430164354492662), (311833155763179734403734260, 1115777091941986019366047588), (25941587645820673475387803, 112450989115781741507520317), (54666391283223210543929063, 170968066293255019993865262), (45035706950077288894951141, 144040017882392615666963406), (24193616254422855467704754, 101284649826272824723555109), (84949267814459641222039450, 330539204891533818433795167), (43642113877351382816092130, 176373919341391398732387086)]),
  (31, []),
  (163, []),
  (29, []),
  (317, []),
  (151, [])]
private def cert13_120 : List Row := [
  (349, []),
  (1103, []),
  (1321, []),
  (103, []),
  (43, []),
  (67, []),
  (576, [(130210440728770179342079220, 400999986600769652288857268), (67061663960126236787947324, 218387160902408845966761197), (23629094912982707178701020, 86896252802096712532068307), (70218438667240247094927573, 229816977923932369766951754), (79869889363918631006111675, 266858723505244518761815267), (173186978688364106799935307, 607269758739122438276399286), (45192201123804041940420957, 181162069939408302092900525), (25120254110965200669164371, 83426430963575436760150242), (78295115120583796382655631, 245441546821799388512231465), (40927003725141292571426064, 154874648410995710028338896), (20687487929621132579688727, 82551796802772280743202229), (223828114602657029668317328, 714934188703642409098569843)]),
  (109, []),
  (107, []),
  (3257, []),
  (197, []),
  (811, []),
  (37, []),
  (359, []),
  (3463, [(49886879962372612802878574, 159120766574737757579806604), (32474562437429737250783405, 125670772908274500274108160), (30480697731692642536778044, 92178070222007252859240187), (113278242962602772852232462, 402360384578646768511007651), (33233415548314702626229829, 123039874145918784512898305), (58382072432482941831482029, 196418542381790149914275142), (20611556200683904835480026, 78168187821486527125302815), (83510020407402806177612351, 328787158002209571063023700), (14793237537783531324402859, 65211687358889375457623422), (50685703372623909954265256, 181856938496159090162680184), (42924498129442660370357766, 151840193505950413460628770), (30253396526590290456938488, 116031066123737694579641201)]),
  (1609, []),
  (2141, []),
  (641, []),
  (4689, [(23904928871515991834128881, 87787590691199317829799570), (45775231684993148115532579, 148049848718059081937218534), (53716112581930159178424636, 185859075615897457853028214), (21379200912270609346195336, 76403246775191475234143177), (44156955560775216294645330, 150498274263940191079186099), (23756521147328181865456691, 100250050656675758608765002), (34420707899519985184691111, 122921045690935146735528796), (26855918668202723173211887, 94506162704128777210236872), (39931794082453509838492179, 136595075371698469110033491), (22151035593302303023975484, 83982032142291100568393256), (24152831424002966723249875, 98570398566020909431036497), (20315774718787077371411252, 85603076915355557355519539)]),
  (19, []),
  (277, []),
  (17, []),
  (47, []),
  (1583, []),
  (89, []),
  (1051, []),
  (31, []),
  (157, []),
  (2089, []),
  (59, [])]
private def cert13_150 : List Row := [
  (79, []),
  (173, []),
  (113, []),
  (443, []),
  (2063, []),
  (193, []),
  (1319, [(21059769647922244820024129, 79395814548594299245688085), (11455976328154708327307135, 49010666170464913661224218), (194665059077660875868320858, 789166399920093019614736917), (108150659805672496891278718331, 412641887394477219530213976376), (106361465034821387508328861, 327944824515104855655555775), (28768980575375366417016975, 112631889389363543258414400), (115176529802291888812803313, 436060740450484135675832574), (12426175552714603683893338, 50244971896314662133376021), (38935938074989644186860574, 117962268952455420534274047), (49002253158633322537540136, 197055427200034948961033856), (65588997507273392461981151, 216580558878339905581653888), (25372016512949798148970761, 96930975248507341980901738)]),
  (41, []),
  (19, []),
  (1531, []),
  (97, []),
  (3049, []),
  (1217, []),
  (23, []),
  (83, []),
  (3023, []),
  (2011, []),
  (43, []),
  (1756, [(35654654255224970997597328, 113772556311533935844837526), (52524895900016312767794920, 206434651874016895222774692), (61413233194863945149551339, 189342494717476557821343171), (13218677987699936416076970, 46144843998791158335666144), (14182067110404064701011658, 52684502432775920635689246), (49951514732106382172855021, 205025217462487769509666438), (14100668046539962944315466, 47414986361815742324577967), (54642079592742227462965561, 188375273209256659997469508), (40433265455459248475865846, 139170293200043305535228662), (28462593943562610285406340, 96282537841563562594688691), (14235900949717436134567907, 45759823369749826536152346), (53993865040280126802655162, 217153520357472446075785687)]),
  (37, []),
  (2796, [(22945359556892983455446351, 89191777234813050258427838), (20909345084779983833838599, 73568572804632678133664455), (21441719699096088438251539, 67883761490476891618817001), (15969081454231894737122499, 63419923946624297574681967), (21328181077473002969039657, 71034884949255467259015923), (19810302784128263765861878, 85386789619411525154727424), (22731322599321226453647433, 71325101251638884038309801), (26814060332693409527799518, 89740876164116667870107883), (22587096822071941928975789, 79202528521885258112205189), (22770827445792188241550575, 73657841213397449392778685), (14048122876339975997075583, 55611714274768883374842948), (10586457417825923577212368, 45160153451626480899287325)]),
  (373, []),
  (397, []),
  (2971, []),
  (11, []),
  (29, []),
  (1817, [(13301628823993934519459350, 50103931264059896946999238), (172361906098937181187495014, 541484856464469111341777461), (42169326794246923680071189, 152170123739877022073523476), (34542142670260840532913181, 123193801984572519164442195), (16043452918383631318222104, 61584323220829541032038858), (37925887248443624726984765, 140086353911078918009830224), (11871317009437405032978778, 39571730392220439930230519), (18537324274746848607585074, 68658328209138228338456294), (22920334529604271773655264, 89370376440169230845159795), (10173608103589016124762421, 45386719949742546682756493), (60038836270971797047686774, 186546518389251969817914816), (12433784835948406446201668, 51807684611969833539663555)]),
  (31, []),
  (653, []),
  (733, [])]
private def cert13_180 : List Row := [
  (3301, [(33224806493741769539942229, 106009669893063394618576436), (29322976596402571261468498, 107519037856783917226203851), (14002009616754968279673289, 58091791579328357386727378), (26492984189804950812202231, 97864184202711327220852696), (51511950313382577440113073, 197035795395167394424286084), (17204420942444309504591409, 62724494714744981676234739), (44844525909917676972045137, 167715748613813639153908062), (84111092218485363842312099, 332654792208376864066001389), (11469859793918486898827883, 40158439424469587436205123), (15714041179128353115067949, 64263911856707053917603678), (10329015034484554162376593, 44865140188429082483579894), (34947507395548252114361032, 136405840306611183899711065)]),
  (139, []),
  (233, []),
  (1453, []),
  (1933, []),
  (263, []),
  (251, []),
  (5, []),
  (821, []),
  (61, []),
  (1907, []),
  (1427, []),
  (67, []),
  (947, []),
  (2718, [(5156725299588774726480084399, 15539074336917241636208069737), (14078818177514660345031936, 44819386169918814327324431), (37289915995943603180112706, 151118788871713702874264131), (13899326862970190188879621, 45861536282374527676736945), (17426916029234057952280022, 73690628937498973766531209), (15437051387562285587758214, 48782707956272904980789124), (13759571684807557461377952, 51981999630231238605636049), (9668092164296706479728661, 34493754270922770338115818), (32877974694986130496071189, 111287434180229136266580417), (23163350988630614963312069, 93542028941811224336611369), (50479411878802309355094017, 222657432847037013094580228), (8826624803256276633168482, 40214516260973609784445562)]),
  (101, []),
  (19, []),
  (563, []),
  (137, []),
  (467, []),
  (1324, [(26114265354473848335762631, 114952042775678527870862891), (46101862693929925178715007, 148891609336303575796597295), (12221929483030775526003239, 45143468950254146259538250), (6150177465654854881034424, 22840131140126957358516898), (30719131945136423658335222, 101020635367951154547707379), (21846549230605367076360854, 70982459480411358962955388), (39191154616493990166940235, 135667672046404391187331724), (15967106362302938035454284, 67076882481177177319982057), (178389548203104223029866835, 567379250543496389225869803), (12684862602744027730542876, 45725395753908652322816631), (19904381996655542574483431, 73358813550074684055734981), (10968942868266560840719602, 44149006928929862048789640)]),
  (2789, []),
  (53, []),
  (347, []),
  (191, []),
  (307, []),
  (149, []),
  (11, []),
  (59, []),
  (23, [])]
private def cert13_210 : List Row := [
  (127, []),
  (227, []),
  (1087, []),
  (2711, []),
  (601, []),
  (71, []),
  (769, []),
  (179, []),
  (487, []),
  (167, []),
  (1777, []),
  (2659, []),
  (1061, []),
  (7, []),
  (1891, [(21414884141335017588801271, 82273340314569624933910471), (12730346442338664586596654, 44266785228962907281046373), (20875891868657945183793409, 63807747932282644219634460), (69961478565142653340580786, 252970687675163685549214890), (29559529823616132077980175, 107617304508198436755087663), (17618238988560534603053523, 72559847927184975600397199), (5546432181546791995741125, 20873473263780333701691678), (7390093649969261310099943, 22134554356317302050862050), (8547100211427860250014730, 34326902245907647804948379), (89338891744101689281981804, 294915081155910108492932047), (11203331230503493880639068, 36793175418488712764959907), (7780058292883982489509423, 29074302145746398066417923)]),
  (2633, []),
  (103, []),
  (131, []),
  (5171, [(12326847269781429422289414, 41836780755298941478470526), (39262780937406069623951094, 121977241959171114697580611), (8586994859193354646208437, 35436472049361166194015984), (8462851775645486377540271, 27562087409517317185725165), (7924568970691167333829902, 28501090714600737384675737), (8823808960988941629451599, 35495052611207799823762321), (5754620072103834417795954, 21092194832690258930559993), (8181382687138223783562834, 30956750366607911810838980), (10710343500013236557318780, 43912103892084505706695369), (23941910907933225440578864, 78442943079588881370577619), (8897523071798838120061871, 30758454009828000634025939), (6274796210369176887045413, 21284320342477170979841240)]),
  (79, []),
  (743, []),
  (1297, []),
  (23, []),
  (89, []),
  (271, []),
  (107, []),
  (109, []),
  (73, []),
  (1699, []),
  (41, [])]
private def cert13_240 : List Row := [
  (461, []),
  (281, []),
  (1009, []),
  (37, []),
  (239, []),
  (2503, []),
  (1122, [(180137251507752289025196095, 643531399236102293909795714), (15923871617226462677901319, 52927616728938485298510936), (4671953051340501187325677, 14208051653928812536094252), (14528276832500287711809999, 51403058974926056407110821), (50590317442992557044308945, 177928671634874756992772802), (139801151410245401459240169, 439711159419798799227916912), (6992313112047836653511151, 24928347239046255026897743), (8282332111224106259613117, 29820891055971738043420413), (3643430701439086199208045, 12922489445770191894932685), (20858808168346490517631693, 67855273054315127843110325), (5243622753487420389346294, 19831393666158708760870004), (8100330935771154198314254, 30199702150958179349793347)]),
  (83, []),
  (2547, [(6769060771326684540414933, 23098209096072405493591797), (13299908793054527310612409, 53183505681909836883851224), (7479724307998928429346514, 23534582551396231080222586), (13742611711228008575882174, 49632830364183793433417846), (3558603673403519346480379, 13902477912397527633932003), (45908735803745962870886963, 155421714150193443224658390), (2885227555411853922495842, 10090721135639962530959902), (25598566716609059883808148, 92673540695324195756187965), (4824882041923731612559242, 14695025909957807836230922), (15014671522315518036475869, 45889877073147936867839769), (6867988285457254881773250, 25683177089666665291781294), (4356734366184033666868434, 18441972181090433640889160)]),
  (2477, []),
  (61, []),
  (11, []),
  (983, []),
  (43, []),
  (3088, [(6843666455681282008397325, 24962713521928954927786136), (14840220339240508773663996, 59957845672121345913768893), (31728287359545382281740289, 115500772670685549183402035), (4339103516073042018090232, 17263518057653044569298701), (125493503262782485590973503, 487729897512713229403366353), (3577891989541417904614277, 15844683308528605960819465), (6527094815144075537114891, 20002066299577508284226145), (3367824978681143302890148, 13618971780386827858117554), (5551951823943987469384676, 20988644125162714454043431), (2726600694746959564631426, 8989930026999017485534770), (4231505206729809723995490, 16101265579120753682377950), (3537607708990151250994352, 12072904270400071755103516)]),
  (53, []),
  (1621, []),
  (97, []),
  (691, []),
  (67, []),
  (283, []),
  (2399, []),
  (29, []),
  (1193, []),
  (2763, [(5008446301257876368841064, 16342810626042630972987737), (7803844923164351873544259, 26358775615832367689850439), (618591912498213559160406659, 2197597608683237438021622834), (46453360968673835306518629, 190658987285035889357407668), (6653610451455142143587944, 27859143047075893023297584), (4586556794165580818100940, 18419624749971834652651144), (7180520508964310895278994, 31076850604632362306363130), (3632465345212709988652638, 13777489482896878681219768), (13763241181817064980046979, 41684436206975795646067549), (12744089016280751912085607, 51880875634500220688734039), (8032917624247237632957637, 31665819515953449048793419), (10407078289526594204730104, 38243749639653110320072452)]),
  (113, []),
  (2548, [(3762833188627736854828840, 14941515596426792512237040), (3921801273653356938684298, 15540094425043055496776450), (14466336708958811857785905, 47863278557078727720711626), (81802248906711616747150878, 294304156676918416514885022), (4990332791608240835503760, 20626448998801944052895420), (17270869939560855258608015, 71362184911665251897405597), (4873757309935740202505401, 14907945077504461881527497), (3077154679204782466169459, 12343202758405724450661312), (6973396288420990034053853, 30178478145471469510863881), (3163665551740817185119159, 12090159634057882990890903), (8571906400504337539100809, 28565761263323810779194424), (17806319623458013191603653, 60525564597641909315535618)]),
  (59, []),
  (523, []),
  (2347, [])]
private def cert13_270 : List Row := [
  (151, []),
  (389, []),
  (19, []),
  (211, []),
  (1543, []),
  (577, []),
  (2104, [(18103812044786359761408890, 70339901056717442059769995), (5832955004263996363755180, 18789110700118477765136139), (7179164364847959835064261, 25050549886719795331345259), (4747102939862590175958327, 16636385704581685074112033), (3880444899908639376489626, 13467859843179616198140634), (4253264563574337292636145, 14954268758497060435061783), (2913002597485768187349000, 9238093128104687043429262), (51527955963079278407017407, 203270697577432183896034816), (10787532131410703118127144, 34316527911336272133837624), (40358851479584250988575776, 143471654981126547405919199), (6588614022631093065945661, 29039795190930216647414646), (2350132122528304843083055, 9721861348650657895486326)]),
  (17, []),
  (199, []),
  (163, []),
  (41, []),
  (2269, []),
  (181, []),
  (47, []),
  (409, []),
  (2243, []),
  (71, []),
  (223, []),
  (1184, [(6196116243066004060428092, 21724256825662150288284353), (1595045842821777951433277, 6647847446424083877540398), (1831865817287967493196901, 6793101418088900744002914), (3060942853382925695961108, 9359596591409977694125551), (4412118007302632084909199, 15740292201917805502262099), (12880982189492612359730459, 43183928261533365162671396), (2097224552479905077409269, 7296380518993254842058647), (2151384544958256033373499, 6737369956502819422761198), (4820262111793849399440645, 16411357337636272985874054), (3330324036628789223992532, 12879982686019327979526121), (4867131489048060195237683, 16252363075219777985098065), (3860688292221818435754207, 11924938451584699719751504)]),
  (739, []),
  (4125, [(17005983000611136064273594, 57529369599025171548662972), (3795725881766354792098359, 13453495604430774215415847), (1701664501017504062844087, 7143952204842516813395911), (3184637623784531114685159, 10286781083185485823096714), (2250018255336200825604573, 7620999761944662284646663), (2919420871780791828808565, 10293052142989202715155452), (3032651295835154091215853, 9552340322391844641562794), (76175741394692045179630762, 292699933435385660132275287), (3716029310755635255249611, 13106479090928191124355542), (3078709274664957805095661, 11877070242267819295083910), (3542041639583938699472801, 14922735237231310100093177), (2670659949401514589591307, 9555082453109739585144187)]),
  (29, []),
  (293, []),
  (313, []),
  (257, []),
  (11, []),
  (101, []),
  (433, []),
  (1439, []),
  (269, [])]
private def cert13_300 : List Row := [
  (613, []),
  (31, []),
  (853, []),
  (1063, []),
  (157, []),
  (2113, []),
  (383, []),
  (7, []),
  (79, []),
  (2087, []),
  (73, []),
  (61, []),
  (827, []),
  (229, []),
  (587, []),
  (2, []),
  (1361, []),
  (37, []),
  (902, [(1130418009689740796051414, 3664425102385400329168361), (2083678825101969863032453, 6441095299804311416238049), (2301621540071266042049804, 9322019827503050512610994), (2116834077889739996728384, 7278129075286927792071310), (2842948290273564729362729, 11127133272276764054325751), (7181535903093395187207844, 21953020397894914894154900), (1223395376782952642731079, 5294336650315238789318644), (3759299464642718092497250, 15291884887311855432347189), (1193780378670305647409776, 4203986973649711696256722), (103666176217412165145266928, 372865549587471940380683875), (4023757907135149722323938, 12209133518642153420728889), (2956016602994127095147060, 9364488098913702337531448)]),
  (337, []),
  (139, []),
  (41, []),
  (89, []),
  (499, []),
  (173, []),
  (661, []),
  (67, []),
  (197, []),
  (17, []),
  (103, [])]
private def cert13_330 : List Row := [
  (83, []),
  (3, []),
  (31, []),
  (1931, []),
  (1283, []),
  (137, []),
  (3475, [(566457718065594200065405, 2652444589714613346894831), (7185112304432941385003907, 26123532173477837930143699), (2224902126437625908602954, 9518382742405401796709069), (964879043955188033080675, 3123419039339694877256852), (5888210141094972938391576, 20026412705839517822576582), (770478628336587302103651, 2538354074025635373377068), (4456274102863423075147823, 17220896126390723888907547), (2171951599675553357258886, 6644614603559971397875230), (757771658858794182370687, 2775092258025673309446902), (1258922427690073238268486, 4737395903012425057231121), (1013344672212848335706959, 3325382701289182167690999), (2692149008993512317933338, 9691985220155382333189047)]),
  (127, []),
  (2970, [(2465742904921622039897887, 9967229270597219061444018), (645525120170258149361952, 2149328473028600975264812), (2330943473692993132875865, 8832859721835659212478090), (7667836889481504806601988, 25095957159764836589685923), (824106741743569161287867, 2678159591799959317359426), (19046347521397426679712604, 75409790089526504513101814), (817999893583970447531717, 3080584460877266860609320), (37618917275350266540965002, 141466133862228450319998888), (522555456076565108993417, 2393366947818651045049408), (571774496053184970934573, 2293381173836223480482582), (6628612095885938257285701, 20583957706985580688787683), (1695482118479792061745436, 6091457965482480826916411)]),
  (43, []),
  (419, []),
  (1879, []),
  (107, []),
  (311, []),
  (359, [(1018577056539946670160340, 3943817901721403734364152), (1570668810558502975221459, 6038565948181768237602416), (878354158280286929670426, 2783682074606155588863580), (2024848520823679120711552, 6578034086195909810584072), (3617667436509319791420338, 15118223218327712941155286), (910932384195452268804660, 3901668711480838221850454), (527158151105627038901253, 2325008757063055007648175), (702245060056354258950782, 2930170331559443585999732), (640648748094785340666924, 2286876300228204984732750), (7703717019819186359148263, 29533912492772655200908779), (589029217654728838048488, 2464057733772590629511426), (6245489490413505129697466, 22684092216543740009170934)]),
  (109, []),
  (1231, []),
  (23, []),
  (193, []),
  (29, []),
  (331, []),
  (907, []),
  (241, []),
  (1801, []),
  (97, []),
  (149, []),
  (509, []),
  (71, []),
  (131, []),
  (881, [])]
private def cert13_360 : List Row := [
  (494, [(1866275168703428463567977, 6067618258469698078984962), (691202225120806904718202, 2720731040132529240228533), (2792430843753527552524739, 11969089539455707232702718), (1233845098344167590851589, 4331958368443077891327535), (1400650011906447196663585, 5311556927881680472457563), (722198127367915224355954, 2946620654066408384504306), (407789150183151395655870, 1345874181602559226973753), (582221913125016969887904, 2029939904429293625784413), (444015884231789119615692, 1440354735555827518455906), (1506691889221347296930033, 6421266412994890139430383), (503131865207796112643423, 1871135880844833381930057), (380749529337727664879977, 1398295900970604565014145)]),
  (53, []),
  (41, []),
  (31, []),
  (1153, []),
  (1723, []),
  (1863, [(399734571469390543210961, 1263157609965654943987107), (496274027016381619138778, 1633011055841950288706102), (801480746324558588013217, 2754113886933120671618845), (368879640213001535723743, 1406828425046916799964283), (370670216197479566827112, 1473126644366358178995325), (2665446654989875249370950, 8985294643560427163354825), (967923470409498579376155, 2974679316949578962374035), (552385909357497254359912, 2399614025486368044287362), (6415153093062437835023016, 23104203141042747087338572), (425495535941108600849444, 1857408461817746687245631), (715587101351524777012864, 2222956935649283577339110), (1932839105807837885450008, 6802089852909935399910334)]),
  (19, []),
  (2005, [(340517701914403519619253, 1148452712201628150501990), (649234400232760767188499, 2386375847292701315290860), (2422668205180991156126285, 9206438836792950988522774), (1423624869286399903505689, 5091827951928602039524235), (527090557115354588850780, 2149158676501384704977772), (565490786093175177240362, 1782044328903778898373246), (4771913805677782193395960, 19677711783937191542325598), (503830489854935424823539, 1612586451737132090096239), (2868824485262997146702361, 10357038150840350705127657), (704430275617744563706343, 2626703292534100544526691), (834949085043071915026601, 2542482639925554919513019), (13823278158932271051708065, 44916189627823950885669618)]),
  (1697, []),
  (23, []),
  (421, []),
  (61, []),
  (557, []),
  (2970, [(312229191047273613230087, 1000787244776848649631874), (829681027311670397740947, 2777673630632737026145828), (2446809571760094625377547, 10839676279863440745893863), (603470744963660321863289, 2080113805789511840435856), (682140657949452024446390, 2103469763499845309795986), (1370798488287654460641219, 4533773049046101828872398), (486408250518812307533351, 1764407170147153886286155), (3250484140716656791803653, 14423385989834800334916535), (1255490059357767887155562, 5267979114071569095813329), (269026310246387076243946, 877717912100469613712582), (269297194039499005998231, 1081762180236318496433582), (2094482293798241964760458, 7604434274489862691324887)]),
  (829, []),
  (367, []),
  (47, []),
  (113, []),
  (17, []),
  (1252, [(560535917301497480412823, 2414476528888030431892741), (475852992322177574215793, 1731681465605212941859433), (2154302273546265205299929, 8288425470264599326535635), (1008309099336403966253710, 3155264025089661847155102), (342735591753821812296979, 1238372597586923533252060), (392295936044128678736982, 1539460714982173219009374), (1188166668682645534258142, 4082125936526756488292272), (3462941078324919519786198, 12294174684229833113681524), (482643091234525862926350, 1774157007138031692718114), (324361830974526834072741, 984174287316196449115741), (1034703039757930061844590, 3628460867876666635654856), (455657291378087717391977, 1548975183575707150884490)]),
  (1619, []),
  (43, []),
  (73, []),
  (457, []),
  (59, []),
  (167, []),
  (79, []),
  (1049, []),
  (1567, [])]
private def cert13_390 : List Row := [
  (829, [(2012079496021558604110077, 7782695377860775738939452), (424457423828709792123413, 1511764239040227335223267), (177683958506046082949456, 667068171852738174667453), (430931543361740414517924, 1620728707277076389533692), (1705103127135021331151566, 6010330882137075519738556), (161116316087958023556987, 667579708076953908005306), (1341641842546192786804952, 4500634343217246618273355), (182024147276257983437333, 593630088450725756228445), (1681867504983187738599481, 6131558412271282618816255), (638938231710528553117969, 2663828856663246757674176), (249531959844316321346434, 854745236042976449580861), (320611851272074223655653, 1062160076743940549410365)]),
  (37, []),
  (619, []),
  (67, []),
  (31, []),
  (191, []),
  (179, []),
  (101, []),
  (431, []),
  (751, []),
  (997, []),
  (1489, []),
  (593, []),
  (41, []),
  (1553, [(409928854672641988448261, 1309790262335373095932673), (103856755843143034704166, 360713624529622108303972), (139067537264265746665338, 477908496176978940798486), (243769168393950454664751, 755030996005779948801922), (212559735932151307657906, 662852889891218837776115), (735575541026004870544881, 2691351794035697597416505), (184973088734518532393958, 623387447318598552841539), (26021389614467949236354306, 113082923704114080282402072), (872176428571315115077793, 3403441294389432446673556), (493138275599337496191191, 1767951655040382328159247), (1204870448736705162324248, 4895020590718311448070132), (182722103408287426793635, 660159061931706513502236)]),
  (19, []),
  (971, []),
  (29, []),
  (2370, [(2447336301062862442459805, 8716720122772902644426378), (143145040096281642981697, 558221041220334046160401), (242199916911187096170416, 756600858479657851697705), (579220261685990085511340, 1861307721491959475429976), (110578276897670963151794, 371893348884779289718511), (357657903228369957075393, 1289956654861590711706247), (104386359517203343143216, 384583193799570793657578), (861969866239861514272975, 3311625233960886197963448), (262871738128505413802026, 926257119898175121941468), (158254499908314008745752, 497103563037038381009587), (411977862011683337963904, 1260362540209578678992790), (103908712087129555928739, 359721302458314081418163)]),
  (479, []),
  (1385, [(283058539733841568014608, 1066815104627737375254306), (111010324280692127749083, 466143705544607989396532), (492270804602611495382217, 1515504041538432788574419), (217792583958024754744353, 884172710705838372754356), (332384277526902038846843, 1171354444325988921009681), (2093647040493280779797254, 8221172227348887516646584), (165312454036310657292454, 559978096501299461326331), (981812700412245842990292, 3097213897988048568191413), (135765645868404397986389, 468455612251098289178654), (167424544094974522708267, 689721818612237372995362), (320933679074867799320282, 1084300165138812652590126), (263160991644730906239109, 976411249352592633595186)]),
  (89, []),
  (7, []),
  (83, []),
  (53, []),
  (233, []),
  (23, []),
  (277, []),
  (919, []),
  (7, [])]
private def cert13_420 : List Row := [
  (1024, [(362639186291744239979706, 1602327217181669231108915), (66775153528396081137240, 271833530670601737985119), (348456456919783940596581, 1189200194507922841288423), (137511157148169407407747, 561223708436605007397945), (106524036454201093395841, 354802018121932452196872), (698973719469264225101597, 2319940302131887592218864), (71187549632899876557440, 267847021424637538502324), (203616388616704630021973, 634831563898855949734168), (107064275712498698944286, 338664492056150815580793), (402792517054475755135767, 1378242569299036876563545), (869666153268199721422378, 3798542078597085853256077), (355044050490867098936788, 1305803032689970837555169)]),
  (151, []),
  (541, []),
  (673, []),
  (47, []),
  (43, []),
  (379, []),
  (11, []),
  (71, []),
  (1307, []),
  (17, []),
  (647, []),
  (103, []),
  (61, []),
  (1147, [(81096874208801589598570, 311028743308778929659916), (94193530135882417263322, 329819633127945360028863), (168518335024543144363516, 539797300058909993544939), (77582217435383593520173, 261597585559449265159908), (64253096901552133631601, 254846503178131058549487), (128419932467832679884680, 461882001883387562042837), (88382104348493975350510, 344291765550748192092690), (66147104122536791993234, 246954342725987851647444), (93083205658112385518385, 302525171513830448374060), (67941051344876373904029, 289806026740859490649072), (106577027504202953860016, 340363839360576803281463), (96393951723768226004761, 302605960792584128687395)]),
  (317, []),
  (29, []),
  (251, []),
  (227, []),
  (23, []),
  (353, []),
  (1229, []),
  (163, []),
  (19, []),
  (59, []),
  (401, []),
  (135, [(57389015882373601623258, 240456404725740120706104), (34057517937529123609712, 102156697214792661235279), (104091433864282703452431, 395384085595742662247131), (63262323026244826046640, 283132997340184530485835), (35394269936177935873967, 115013702776318787819658), (141664920429845076372655, 470813133835004398038422), (62796412105126757698598, 206009387173985996979781), (160092067816993524372151, 523956333559720819564836), (411358078664544156087423, 1281064851168242566952674), (106816141468226562120286, 415052281476597590553725), (125281553312048106877487, 401083776727745743210981), (180024948313719119789263, 596731310769999635088252)]),
  (17, []),
  (263, []),
  (107, [])]
private def cert13_450 : List Row := [
  (1296, [(325624456674005581167218, 1099904086589160146785633), (31958644135216028078392, 122318554379017780573741), (51434831772831288591515, 209445395239075486072855), (63932385691782196718372, 204518697227209732011337), (25772305685471212875324, 103925649204280020390509), (31114821969108080675967, 124019987764976234104543), (35636042498209355727056, 127064711712912695958621), (243184458213914408959051, 734614183659931794519581), (31983092782114059323795, 130312144878663302388224), (45325326000022360809681, 174639698815038901499841), (551510206298151970716027, 1833798307225020297652603), (45284892935213729014551, 172140435935081149746707)]),
  (97, []),
  (463, []),
  (1151, []),
  (109, []),
  (569, []),
  (73, []),
  (5, []),
  (214, [(18884332307287239813746, 79974932971323792310943), (31480122819227232454555, 108036783998779254458617), (21112405722064887588704, 77643172923464821617159), (18205901965825600986939, 79241652279103474059441), (23323244189490547374829, 87961035204754699759115), (21546113825502318553734, 80343262070956449080650), (45386020886415107025447, 172197012676520685108000), (40892790296486106830719, 133447236049710195868062), (228262557558733258648406, 823797318552399552906254), (394906394928933896180345, 1310401312793886068546817), (129030779744218377342454, 421601684869713820792931), (179567387430072532515485, 612537092708585841503212)]),
  (139, []),
  (67, []),
  (157, []),
  (23, []),
  (181, []),
  (127, []),
  (37, []),
  (79, []),
  (53, []),
  (43, []),
  (349, []),
  (1844, [(11872363941004604495663, 40077105403120166631045), (40102383358646820622957, 145845972675015487653566), (27100483098853939825668, 116779972760242250028259), (16704709467203532699736, 69184387041363937434281), (190394673942696957056985, 668209417285982173044628), (41446472771651975237193, 173320165077369495383011), (17636242631187745189099, 58781519530174015287196), (412343180582801224115001, 1355935641323197680115497), (32745005925759820927215, 114047238141698751975175), (21781718609518587354445, 68406341288472310508101), (12960174788104532093117, 52595661622484740573455), (112823265310140967432718, 377961773540785225799744)]),
  (47, []),
  (137, []),
  (1021, []),
  (302, [(13326088092224112466205, 56311038160927038919162), (16405441477354262562210, 67779416646889288825878), (67610211703063150454272, 296740027459536777377438), (234983391799664944608641, 947107756999487526274870), (22085145635232236377792, 87616483152215853364082), (18493760829330642769040, 59895757903199431714191), (16975791559865711755858, 59829714285019317534769), (34683921947635848937263, 110209286864272181017578), (10070207134782042429929, 38678727920095056029699), (16544407713972779685496, 56564637068972047951707), (16023325546636408505099, 51096986930053276151967), (16888354746782106259988, 61182779486307211608717)]),
  (7, []),
  (633, [(16618620467784453686245, 66269200876421781759355), (15466673104451971462392, 53300211959410361998474), (23869106643787018949769, 76983208802584916641348), (12509165351867657982659, 37345246106642303655779), (53430121749437529472077, 199905786247287432207412), (17192016297956458893126, 62973227699625762833521), (12944872993599052022529, 53939755863334671697114), (28473701651225701985329, 88549121050571516708932), (47018117129306095317664, 178360754295695353473143), (13616605789780402463361, 42958782391184270258790), (108581568836281322174581, 372843595186809169195779), (14355072115727311774293, 50868390792322004253642)]),
  (199, []),
  (659, []),
  (491, [])]
private def cert13_480 : List Row := [
  (340, [(16318932695287112299918, 68618284847890513369098), (34526606322317443193770, 138113177929219248059448), (108710464914819706108369, 453991460787997549497488), (25388138982124766707367, 88305872820139569012395), (24868142071941595709647, 100707725858830045106765), (24140426088896720904758, 87091578945581192994434), (12252606884950673059907, 43459434013595890675691), (21586675559788703789318, 81576291176649619460796), (11495467633083264114004, 37374246653027109588115), (239757465735499015465402, 792843662596900163820733), (13562656526818607999214, 43089661779419468052498), (78674453195672330099511, 343521135122366695725423)]),
  (19, []),
  (11, []),
  (239, []),
  (211, []),
  (41, []),
  (917, [(70067473000232651889149, 212018312970825436791300), (10013992218937701036472, 34014525901379931799149), (11697709912283210013973, 50057198457860811880382), (6493252897002599601391, 21648192793383006819212), (10100938799441277173409, 36677214353624642591246), (31835097483095467163036, 129912796928741553005506), (87775452639736823153640, 309011945464832396746629), (10652952110209876780401, 38249602251483461269462), (214831705084154108102869, 787759940045455412986532), (158737555971366383958634, 611250908871251273513459), (11113724130239560831604, 43097158923867079693108), (12773733319535849562370, 51811428640047725457465)]),
  (31, []),
  (1656, [(14186436317477881588087, 45589370200761131076487), (4787979757651620185794, 15829073008888659994072), (530733435812033248062854, 2090802711106695238679023), (10340637953924853984852, 38275794443799716865853), (6782286366177289331657, 28585475417174468844461), (6441898245447001355828, 27694922280704835916202), (13368194467232822016641, 57769874207387770414494), (9327578246048526096266, 33580233803138746917598), (8311785431069726567854, 26964402602252447761511), (5514132566897027354414, 23218252957846301369202), (70464436308714231418414, 220676576576509848466872), (6213410385673060811236, 20132622103138855049521)]),
  (131, []),
  (607, []),
  (113, []),
  (359, []),
  (11, []),
  (61, []),
  (439, []),
  (83, []),
  (173, []),
  (101, []),
  (71, []),
  (89, []),
  (839, []),
  (37, []),
  (59, []),
  (149, []),
  (271, []),
  (775, [(4092905294076640305080, 16294340349585765071803), (11634785554750520531579, 35816428468055619136297), (3082851453603026829264, 13347653120859392978966), (3350773745162036237695, 11588950890121012522772), (3759224497876273427400, 12066403282232193205890), (172405406367077627351478, 637659539499374208824756), (2385997220055112657701, 8998143747661961278511), (9222785738079141993587, 36458975941983834934957), (3489083249348898480332, 10679355620512050458721), (7734668269383881596976, 33797480274524763532061), (3187628114487143236748, 11791594601174301389966), (3004238033538026058849, 10303896223911604288201)]),
  (5, []),
  (23, []),
  (787, [])]
private def cert13_510 : List Row := [
  (223, []),
  (43, []),
  (307, []),
  (761, []),
  (503, []),
  (17, []),
  (191, [(2250814015259425124768, 7274292669991106118652), (1854048471592037082744, 7013785772341757981994), (1350569243851344684017, 5449217945663632788089), (2255824035427215786323, 8689802441180316297323), (13691560288028009856621, 55516177009423467378605), (1908130906030759090415, 7648367198898926041686), (5694884008664010228788, 19632213366145844483585), (2565180838429538363666, 9528855588615478883019), (2532923264067984334355, 8478853205960829076160), (39723277074867420899307, 175807390679391408629834), (1992235045657115895196, 7848198832855033422983), (2816224223162471472636, 9176531973442860572514)]),
  (7, []),
  (47, []),
  (19, []),
  (53, []),
  (709, []),
  (281, []),
  (29, []),
  (197, []),
  (683, []),
  (41, []),
  (67, []),
  (1215, [(1133424986320889658336, 3413228313357568921120), (1047695783826826578107, 3824409616889277382469), (1338264158568292363340, 4729068248386261077185), (1276650796395589666490, 4078540280462010159025), (1516939541021449526517, 4850454568684793042432), (546658722797924274810, 2472832484286916225774), (1142128866100350267160587, 3563165426896690061565442), (1862206693754544640896, 7891214777536144911877), (1293273076631383708364, 4236717437591309594253), (867569644552905035486, 3215636089198921625365), (1503691316323870245363, 5905473546586791462822), (2908414021508682280815, 10239355537825972456712)]),
  (73, []),
  (78, [(665753121266901063172, 2111880793007011506019), (1235250402664745290412, 4561953733510945310870), (4166473744300381036467, 13432825929281771064733), (1437642521349056126027, 4678102657715694003896), (914475452921957659684, 3816110064182840209572), (3301140255230477738634, 10329283176521575777950), (724196836273819511127, 2399378875525234752599), (632101292065167938885, 2620551170786676616734), (3748352541593701759932, 14675310223258801896217), (2833099849420435185663, 8817728178656871753279), (678027934108235848290, 2731814984348093951078), (1688643478112561967262, 7152234467994852562359)]),
  (23, []),
  (17, []),
  (631, []),
  (994, [(1878547409810769749384, 7595423708215164090242), (1307970455216333778959, 4315823901927951440941), (621040198808866865940, 1930870364161191719893), (825790197138316633809, 2813254466110450562599), (494957961196208525580, 1621224813353578815615), (2934089255197327117205, 10096757919692992397086), (547963534327964176051, 1826258784254519127445), (1356032804227006630890, 5410668645875161436550), (613354784962135501992, 2598810923414402470350), (787204687190687519071, 2947559477315610601657), (569344088863728917902, 2066215624462538405304), (718448926485923012892, 2538272930019844291746)]),
  (103, []),
  (803, [(1252106120687658180757, 5025133272476488460881), (1137793720160178556598, 4362508378033416621163), (5130344055342689881274, 16374752681542996902934), (1509958646596022286529, 4708002909110424698736), (458006260498097705150, 1415004118991073151457), (1319401080065503935588, 4353800173900931957107), (678044903988068949391, 2586544119230763947477), (1155318956525119334236, 3867714768951985761959), (898967835152803069804, 3301789190971898275164), (454670595901852879704, 1423684551843620182078), (538908138180178823422, 2259458386709935028987), (936623489093524174684, 3536304307838837794864)]),
  (11, []),
  (19, []),
  (37, [])]
private def cert13_540 : List Row := [
  (166, [(1590260364063974728065, 5290415629048156528421), (865289411366737424789, 3591046763702304983773), (2788466998378429312967, 8958152105204570372599), (493225952960218918796, 1938792350395758849036), (265580598360127436355, 1239956541515036181673), (5314593809769220947306, 17834034847151091166707), (633303101540358859908, 1918598661067896859363), (655070006761984494669, 2256050216625726562474), (425611421485189760556, 1601933301268597217513), (1878803719050041500044, 5832736691105931614223), (452921976491481149158, 1771835079412047225463), (512066788522540693911, 1824035959330548499700)]),
  (193, []),
  (229, []),
  (283, []),
  (373, []),
  (79, []),
  (124, [(167947496739355707124, 713888455527220644983), (307334108254773529467, 1085797074610173161154), (2254795959406820961395, 7065887224554232394049), (343243972097341699945, 1118695796871478102496), (1179378926083633662505, 4519453788331852176105), (266146991727548380753, 864457230813211001708), (620879401447702123875, 2032589529333131850321), (219391020821266975631, 960649748952231477392), (234369449942812518877, 932493364700358945914), (2046891581878798115449, 6307353743179396285713), (280891740503508866293, 1141739881830859775935), (2488245111878926539375, 8943858432328228872438)]),
  (5, []),
  (97, []),
  (31, []),
  (347, []),
  (257, []),
  (29, []),
  (167, []),
  (43, []),
  (61, []),
  (107, []),
  (19, []),
  (911, [(111337555815479276445, 376848624240615442616), (278673257034956911386, 1142764058161944760399), (152614580332517841490, 476725875527892896387), (168437164649924880037, 634763011004780070447), (70825678076218595945, 260455272206706420590), (255831705477294336389, 1004182763187958490440), (1220912905047409803734, 5337748668965006992326), (249368225140056094479, 1081154176728406752309), (255555717544182590587, 931176899396090528404), (86117949639173425083, 289531388957580718731), (1476853028109472922139, 5763437092001207509710), (164815456763657964184, 558876429502048364921)]),
  (11, []),
  (900, [(603528751107779540228, 1850184199926843769020), (80381548055836633204, 265621854243041028888), (216133195925723271886, 732916619116830266102), (82484497289763635349, 320289319743339378756), (5628576028174632131255, 17690064566656307646178), (2260601144354479314854, 7795750576420436876085), (98169194423922397547, 344897445022836625991), (307302962799367758372, 1083138601790446564511), (123045165182922743219, 402513255819466527700), (312185525488676890157, 1253645156229973820831), (603899256023923910419, 2096842543758433732498), (69424833217071413617, 271057562531781888097)]),
  (449, []),
  (59, []),
  (109, []),
  (773, [(47363755609529040838, 184305007871541724232), (352621562328195135424, 1567376037369946028298), (197259070973493306967, 660519820743201327834), (59052572235238979585, 217678703414399507539), (61294574989279331410, 248012322438184832216), (202219633659237857994, 623633623600720952876), (62922015088828626842, 270292560807856636444), (53029564286760351231, 186406299361586745200), (65275806126351368213, 251463413260119611582), (67040008740870182124, 241681925270883787698), (39368699574063531709, 137475173977105846009), (186172572879868726521, 732409788990546253334)]),
  (47, []),
  (17, []),
  (41, []),
  (269, []),
  (397, [])]
private def cert13_570 : List Row := [
  (71, []),
  (3, []),
  (151, []),
  (53, []),
  (3, []),
  (179, []),
  (37, []),
  (23, []),
  (362, [(21084500793913522399, 74252140122266485281), (93732522941298703198, 362481538020805928891), (25166436323605489184, 82703146474269371319), (13490925538391642417, 52734299492062746377), (10105667899547748237, 39931499895420121328), (55000029704425997374, 214321002072893775740), (9821820135704434540, 40000377657598220278), (16947056177205467037, 51279182103016030034), (20568317739739190618, 66786735415063318635), (17914555880211268609, 61147719017265612186), (23535329995722370535, 92355479418111502351), (10239099909291288304, 42545916467534771849)]),
  (83, []),
  (31, []),
  (29, []),
  (5, []),
  (17, []),
  (212, [(10285627724556038018, 41510829731841255340), (5891280682625415727, 22259301372595329008), (3282488635018965723, 14019277685521642934), (8658043682155865301, 33615677446364438614), (11153856819448926248, 42026913201603455598), (3720870207586702331, 14006889326727576455), (14109073135143383540, 53932524359751879018), (5588382223574505602, 19486063270732445248), (7471551116746557745, 24622033997759701932), (34662653467600776152, 115507063668941698877), (11337235991267084698, 37335683405748468156), (25208866292249391849, 102367717478260344364)]),
  (293, []),
  (191, []),
  (7, []),
  (475, [(2780477244616487858, 9335217748500477017), (4598769090517078239, 14764540650439180279), (106022672139823946480, 462770032945487784496), (5462538534863162749, 20085637689415772501), (4861138971515801804, 21261527576423356649), (2052126661218367905, 7709873060339733480), (8087591503365828916, 29643108761663769597), (19297433447381273226, 62433070694530147285), (6969145927947005689, 22257200587109559295), (1817128440722901958, 7391455208757793728), (3060501179019098081, 13048846269482581436), (4705350251680296542, 17042091358955530040)]),
  (89, []),
  (422, [(2195538516160812829, 7447089523681914196), (1780213765623509946, 5850678879509544791), (2653089681069825468, 8627622470237117993), (2356572366748223898, 8654136438792803388), (3736290095368084494, 11597263198287214430), (5298650224454256415, 22270917083743624949), (1852767245104343610, 6167497181098342818), (1551594697005115126, 6178224807469719544), (2556980990897423561, 9509767634355814558), (2608815937886026322, 9884357332114077424), (3480214161261076395, 11637843148502322057), (3343374337674051941, 11591478403727251573)]),
  (127, []),
  (11, []),
  (241, []),
  (67, []),
  (19, []),
  (35, [(1491826585068132983, 4483488725074522792), (866526299491280533, 3326429643249984566), (679856770989186580, 2509270513501945410), (757429103482477292, 2717254211199129857), (6927805847334900954, 30901712800839264459), (2201638523347370411, 6705988279876247754), (721546940164961866, 2644612529216546140), (1158243007913938534, 4492900076994044517), (693588824497299045, 2568307696971041265), (1095325400070790035, 4532709660352017796), (763820676533649346, 2496587162510211094), (580155545454457745, 2242025699731811932)]),
  (43, []),
  (139, []),
  (101, [])]
private def cert13_600 : List Row := [
  (23, []),
  (7, []),
  (73, []),
  (11, []),
  (113, []),
  (163, []),
  (103, [(90177037600094530, 302389092923896067), (53504815456373188, 190923366109009739), (68941094058124215, 246430459288422969), (116165922173979570, 397388649069839194), (96531742105558660, 312880577534428929), (56613783890316042, 181395717296163735), (1786815215163672801, 5555632283540019642), (208835957891973062, 781760699977578507), (78041871460648310, 234520106468549398), (719659282385490663, 2502369927105561418), (321825034431146411, 1032362025014450162), (164051323304659207, 522074745949487833)]),
  (5, []),
  (41, []),
  (137, []),
  (29, []),
  (31, []),
  (47, []),
  (37, []),
  (19, []),
  (7, []),
  (61, []),
  (17, []),
  (130, [(2029686248046257, 8292230080260235), (1927685751057868, 6894602385102643), (23338105440818829, 82912770236961384), (1290099688901713, 4708623247212318), (666429740522018, 2648254254316688), (1033099336772795, 3503882792677537), (5622003866586101, 18751871769619096), (1985105529675661, 6429767262848990), (1114080374055185, 3588206633757546), (1856218344909003, 7727383655562138), (1333481555958979, 4208369870442653), (1260160430642918, 4520909218078962)]),
  (3, []),
  (107, [(444575808147320, 1769435453516696), (649237917245994, 2059679093755795), (669927521815434, 2628036527813495), (379466694873413, 1315897906946565), (671007702443776, 2135696813133700), (219394690599969, 819107666989442), (328706440700373, 1317610119507334), (4525884055531744, 16487408715335916), (278855078407435, 1046660886686319), (472416648019282, 1447097159664838), (226008151329935, 802278476624052), (345272308741179, 1221352213606530)]),
  (59, []),
  (7, []),
  (23, []),
  (18, [(25690511678743, 88813620362164), (70060166792909, 250350178503250), (15381684044587, 53183975792597), (44256538709216, 166307902942293), (35447338766482, 130349888050542), (20015278912202, 66310631703393), (18515566226352, 57332326847633), (12804669511631, 40584439050663), (23939888506341, 73232953755178), (9985757907703, 37822540209939), (31067844781392, 137319912441991), (16320777935000, 59806069112148)]),
  (11, []),
  (16, [(774737279016, 2738564409629), (910992213669, 3103898059946), (1395355900987, 5288879499357), (1932599966504, 6450655841480), (3744790290511809, 11460416194912632), (2617311378106, 8231888578165), (2816665110912, 10529776223942), (559612413522, 1712903084319), (1812526483111, 5515738384941), (904879872672, 3591240281361), (3675958559395, 13065907601932), (13288207440974, 45154591400194)]),
  (5, []),
  (3, []),
  (7, [])]
private def cert13 : List Row := cert13_0 ++ cert13_30 ++ cert13_60 ++ cert13_90 ++ cert13_120 ++ cert13_150 ++ cert13_180 ++ cert13_210 ++ cert13_240 ++ cert13_270 ++ cert13_300 ++ cert13_330 ++ cert13_360 ++ cert13_390 ++ cert13_420 ++ cert13_450 ++ cert13_480 ++ cert13_510 ++ cert13_540 ++ cert13_570 ++ cert13_600
private theorem cert13_ok : rowsOK 13 630 cert13 = true := by decide +kernel

end
private theorem rows_for {p q : ℕ} (h : p=11 ∨ p=13)
    (hq : q.Prime) (hd : p ∣ q-1) (hql : q ≤ 8192) :
    ∃ r, rowOK p q r = true := by
  obtain ⟨i,hi⟩ := hd
  have hp := hq.one_lt
  have ib : i ≤ 8192/p := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p), Nat.mul_comm, ← hi]
    omega
  have ipos : 1 ≤ i := by
    by_contra! hsmall
    rw [show i=0 by omega,mul_zero] at hi
    omega
  rw [show q=p*i+1 by omega]
  rcases h with rfl|rfl
  · exact rows_correct cert11_ok i ipos ib
  · exact rows_correct cert13_ok i ipos ib

end FiniteCheck

/-- Elimination of the small bases via short witnesses at prime powers. -/
theorem finite_check {p : ℕ} (hp' : p=11 ∨ p=13) {x y z : ℤ} {e : ℕ}
    (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) (hsmall : x.natAbs < 4096) : False := by
  have hp : p.Prime := by rcases hp' with rfl|rfl <;> decide
  have hz := z_large (by omega : 11 ≤ p) he hy hlt h
  have hne : x-y ≠ 0 := by
    intro ht
    exact hlt.ne (congrArg Int.natAbs (sub_eq_zero.mp ht).symm)
  obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd hz.ne'
  have hd := prime_of_powered_factor hp (by omega) hq hqz hxy hne h
  have hqp : p < q := by
    have := hq.one_lt
    have := Nat.le_of_dvd (show 0 < q-1 by omega) hd
    omega
  have hqz' : (q : ℤ) ∣ z := Int.natCast_dvd.mpr hqz
  have hdiv : (q : ℤ)^p ∣ x ^ p - y ^ p := by
    rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqz' _) _
  have hqsmall : q ≤ 8192 := by
    have h₁ : q^p ≤ (x^p-y^p).natAbs := by
      have htri := Int.natAbs_add_le (x^p-y^p) (y^p)
      rw [sub_add_cancel, Int.natAbs_pow, Int.natAbs_pow] at htri
      have := Nat.pow_lt_pow_left hlt hp.ne_zero
      exact Nat.le_of_dvd (by omega) <| Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using hdiv)
    have h₂ := Int.natAbs_sub_le (x^p) (y^p)
    rw [Int.natAbs_pow,Int.natAbs_pow] at h₂
    have h₃ : x.natAbs^p + y.natAbs^p ≤ 8192^p := by
      have hyx := Nat.pow_le_pow_left hlt.le p
      calc
        _ ≤ 2*x.natAbs^p := by omega
        _ ≤ (2:ℕ)^p*4096^p := Nat.mul_le_mul (by
          simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ p by omega))
          (Nat.pow_le_pow_left hsmall.le p)
        _ = _ := by rw [← mul_pow]; norm_num
    by_contra! hh
    exact (Nat.pow_lt_pow_left hh hp.ne_zero).not_ge (h₁.trans (h₂.trans h₃))
  let : Fact q.Prime := ⟨hq⟩
  have hq' := Nat.prime_iff_prime_int.mp hq
  have hqdiff := (dvd_pow_self (q:ℤ) hp.ne_zero).trans hdiv
  have hx : ¬ (q : ℤ) ∣ x := by
    intro hqx
    have hqy := hq'.dvd_of_dvd_pow ((dvd_iff_dvd_of_dvd_sub hqdiff).mp
      (hqx.trans (dvd_pow_self _ hp.ne_zero)))
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      (Int.natCast_dvd.mp hqx) (Int.natCast_dvd.mp hqy) hxy
  have hny : ¬ (q : ℤ) ∣ y := by
    intro hqy
    exact hx <| hq'.dvd_of_dvd_pow <| (dvd_iff_dvd_of_dvd_sub hqdiff).mpr
      (hqy.trans (dvd_pow_self _ hp.ne_zero))
  have hg : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) = (p:ℤ)^e*z^p := by
    apply mul_right_cancel₀ hne
    rw [geom_sum₂_mul,h]
    ring
  have hdiff : ¬ (q : ℤ) ∣ x-y := by
    intro hqxy
    have hnot : ¬ (q : ℤ) ∣ (p:ℤ) := fun hqp' =>
      hqp.not_ge (Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp hqp'))
    apply not_dvd_geom_sum₂ hq' hqxy hx hnot
    rw [hg]
    exact dvd_mul_of_dvd_right (hqz'.trans (dvd_pow_self _ hp.ne_zero)) _
  have hu : (x : ZMod q) ^ p = (y : ZMod q) ^ p := by
    rw [← Int.cast_pow, ← Int.cast_pow]
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mpr hqdiff).symm
  have hyin : (y : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hny
  have hwp : ((x:ZMod q) / y)^p = 1 := by rw [div_pow,hu, div_self (pow_ne_zero _ hyin)]
  have hw : (x:ZMod q) / y ≠ 1 := fun hh =>
    hdiff ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      ((div_eq_one_iff_eq hyin).mp hh).symm)
  obtain ⟨r, hr⟩ := FiniteCheck.rows_for hp' hq hd hqsmall
  obtain ⟨a,b,hab,hs,hb,hm,hl⟩ := FiniteCheck.realize hp hq hr hwp hw
  have hef : (q : ℤ) ∣ x*b-y*a := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [div_mul_eq_mul_div, div_eq_iff hyin] at hm
    exact (mul_comm _ _).trans hm.symm
  exact FiniteCheck.det_nonzero hp hq hqp hx hlt hsmall hdiv hab hs hb hef hl

end StrongFermat

#print axioms StrongFermat.finite_check

/-! # The diagonal Strong Fermat theorem, with explicit inputs

The all-height p ≥ 11 conclusion below takes a single general height estimate.
The all-prime conclusion also takes exactly the two small-exponent cases.
No exceptional prime or auxiliary class group assumption is suppressed.
-/
namespace StrongFermat

theorem ordered_ge_eleven (H : HeightInput) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} {e : ℕ} (he : e ≤ 1) (hxy : x.natAbs.Coprime y.natAbs)
    (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs)
    (h : x^p-y^p=(x-y)*(p:ℤ)^e*z^p) : False := by
  obtain ⟨hp',hb⟩ := residual H hp hp11 he hxy hy hlt h
  exact finite_check hp' he hxy hy hlt h hb

/-- All signed, coprime nonzero bases. The sum convention includes equality. -/
theorem ge_eleven (H : HeightInput) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} {e : ℕ} (he : e ≤ 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i*y^(p-1-i)) = (p:ℤ)^e*z^p) :
    x = (-1 : ℤ)^(1-e)*y ∧ x.natAbs = 1 ∧ y.natAbs = 1 ∧ z = 1 :=
  normalize hp (by omega) he
    (fun _ _ _ yn lt cop eq => ordered_ge_eleven H hp hp11 he cop yn lt eq)
    hx hy hxy h

/-- Ordered small-prime obligation. The written proof uses a Jacobian at
each of 5 and 7. These two cases are not formalized here. -/
def SmallCase (p : ℕ) : Prop :=
  ∀ (x y z : ℤ) (e : ℕ), e ≤ 1 → y ≠ 0 → y.natAbs < x.natAbs →
    x.natAbs.Coprime y.natAbs → x^p-y^p=(x-y)*(p:ℤ)^e*z^p → False

/-- The full reduction. No bound on p or on the input heights. -/
theorem all_primes (H : HeightInput) (five : SmallCase 5) (seven : SmallCase 7)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x y z : ℤ} {e : ℕ} (he : e ≤ 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i*y^(p-1-i)) = (p:ℤ)^e*z^p) :
    x = (-1 : ℤ)^(1-e)*y ∧ x.natAbs = 1 ∧ y.natAbs = 1 ∧ z = 1 := by
  by_cases hp11 : 11 ≤ p
  · exact ge_eleven H hp hp11 he hx hy hxy h
  refine normalize hp hp5 he ?_ hx hy hxy h
  have hsmall : p = 5 ∨ p = 7 := by
    interval_cases p <;> revert hp <;> decide
  intro u v w
  rcases hsmall with rfl | rfl
  · exact five u v w e he
  · exact seven u v w e he

end StrongFermat
#print axioms StrongFermat.ge_eleven
#print axioms StrongFermat.all_primes

/-!
# The norm formulation, with arbitrary ramification exponent

The substitution (x,y) = (u,-v) gives the norm of u+vζ in the usual
cyclotomic field. This module works with the explicit homogeneous polynomial.
The identification with a field norm is outside this formalization.
-/

namespace StrongFermat

theorem ramification_le_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x y z : ℤ} {e : ℕ} (hxy : x.natAbs.Coprime y.natAbs)
    (h : (∑ i ∈ Finset.range p, x^i*y^(p-1-i)) = (p:ℤ)^e*z^p) :
    e ≤ 1 := by
  by_contra! h1
  have hd : (p : ℤ) ∣ x ^ p - y ^ p := by
    rw [← geom_sum₂_mul,h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have hdiff : (p : ℤ) ∣ x - y := by
    have H := dvd_sub (dvd_add hd (Int.prime_dvd_pow_self_sub hp y))
      (Int.prime_dvd_pow_self_sub hp x)
    ring_nf at H ⊢
    exact H
  have hx : ¬ (p : ℤ) ∣ x := by
    intro hy
    have hpy := dvd_sub hy hdiff
    rw [sub_sub_cancel] at hpy
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Int.natCast_dvd.mp hy)
      (Int.natCast_dvd.mp hpy) hxy
  have hh := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp)
    (hp.odd_of_ne_two (by omega)) hdiff hx
  rw [h] at hh
  have hbad := ((emultiplicity_eq_coe (n := 1) (a := (p:ℤ))
    (b := (p:ℤ)^e*z^p)).mp (by rw [Nat.cast_one]; exact hh)).2
  exact hbad (dvd_mul_of_dvd_left (pow_dvd_pow _ (show 1+1 ≤ e by omega)) _)

private theorem axis_case {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x y z : ℤ} {e : ℕ} (hxy : x.natAbs.Coprime y.natAbs)
    (h0 : x = 0 ∨ y = 0)
    (h : (∑ i ∈ Finset.range p, x^i*y^(p-1-i)) = (p:ℤ)^e*z^p) :
    e = 0 ∧ z = 1 ∧ x.natAbs + y.natAbs = 1 := by
  have hodd := hp.odd_of_ne_two (by omega)
  have h1 : x.natAbs + y.natAbs = 1 := by
    rcases h0 with rfl | rfl <;> simpa using hxy
  have hne : x - y ≠ 0 := by omega
  have eq (a : ℤ) (ha : a.natAbs ≤ 1) : a^p = a := by
    rcases (show a = 0 ∨ a = 1 ∨ a = -1 by omega) with rfl|rfl|rfl
    · exact zero_pow hp.ne_zero
    · exact one_pow p
    · exact hodd.neg_one_pow
  have hm := geom_sum₂_mul x y p
  rw [h,eq x (by omega),eq y (by omega)] at hm
  have hh := mul_right_cancel₀ hne (hm.trans (one_mul (x-y)).symm)
  have he : e = 0 := by
    by_contra hn
    have hdiv : (p:ℤ) ∣ (1:ℤ) := by
      rw [← hh]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hn) _
    exact hp.not_dvd_one (by simpa using Int.natCast_dvd.mp hdiv)
  rw [he,pow_zero,one_mul] at hh
  exact ⟨he,hodd.pow_inj.mp (hh.trans (one_pow p).symm),h1⟩

/-- All primitive integer pairs, including the axes. For e = 0 the
nonzero case is u = v, and for e = 1 it is u = -v. -/
theorem norm_form (H : HeightInput) (five : SmallCase 5) (seven : SmallCase 7)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (h : (∑ i ∈ Finset.range p, u^i*(-v)^(p-1-i)) = (p:ℤ)^e*z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) := by
  have hc : u.natAbs.Coprime (-v).natAbs := by simpa
  by_cases h0 : u = 0 ∨ -v = 0
  · obtain ⟨he,hz,h1⟩ := axis_case hp hp5 hc h0 h
    exact ⟨hz,Or.inl ⟨he,by simpa using h1⟩⟩
  have he := ramification_le_one hp hp5 hc h
  obtain ⟨hu,hv⟩ := not_or.mp h0
  obtain ⟨huv',hu1,_,hz⟩ := all_primes H five seven hp hp5 he hu hv hc h
  refine ⟨hz,Or.inr ?_⟩
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using huv',hu1⟩
  · exact Or.inr ⟨rfl,by simpa using huv',hu1⟩

/-- Norm-polynomial classification at p ≥ 11 with no small-prime assumptions. -/
theorem norm_ge_eleven (H : HeightInput) 
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {u v z : ℤ} {e : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (h : (∑ i ∈ Finset.range p, u^i*(-v)^(p-1-i)) = (p:ℤ)^e*z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) := by
  have hc : u.natAbs.Coprime (-v).natAbs := by simpa
  by_cases h0 : u = 0 ∨ -v = 0
  · obtain ⟨he,hz,h1⟩ := axis_case hp (by omega) hc h0 h
    exact ⟨hz,Or.inl ⟨he,by simpa using h1⟩⟩
  have he := ramification_le_one hp (by omega) hc h
  obtain ⟨hu,hv⟩ := not_or.mp h0
  obtain ⟨huv',hu1,_,hz⟩ := ge_eleven H hp hp11 he hu hv hc h
  refine ⟨hz,Or.inr ?_⟩
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using huv',hu1⟩
  · exact Or.inr ⟨rfl,by simpa using huv',hu1⟩

end StrongFermat

#print axioms StrongFermat.norm_ge_eleven
#print axioms StrongFermat.ramification_le_one
#print axioms StrongFermat.norm_form

/-!
The final local linear algebra of the small-prime argument.  No hypothesis about the
Strong Fermat equation is included here.  The Jacobian rank bound and
the local estimates giving these residue rows must be proved separately.
-/

namespace StrongFermat.SmallResidues

inductive Branch where
  | ram | unit | zero

/-- Nodes after the indicated row differences, with all scalar factors retained. -/
def node {p : ℕ} (b : Branch) (i : ZMod p) : ZMod p :=
  match b with
  | .ram => -(i ^ 2)
  | .unit => -(3 * i ^ 2)⁻¹
  | .zero => i⁻¹

/-- The first row has exponent zero.  The first column corresponds to i = 1. -/
def rows (p g : ℕ) (b : Branch) : Matrix (Fin g) (Fin g) (ZMod p) :=
  Matrix.of fun a j => (node b (j.val + 1 : ZMod p)) ^ a.val

def detFive : Branch → ZMod 5
  | .ram => 2
  | .unit => 4
  | .zero => 2

def detSeven : Branch → ZMod 7
  | .ram => 6
  | .unit => 6
  | .zero => 5

theorem atFive (b : Branch) :
    (rows 5 2 b).det = detFive b ∧ detFive b ≠ 0 := by
  rw [Matrix.det_fin_two]
  cases b <;> decide +kernel

theorem atSeven (b : Branch) :
    (rows 7 3 b).det = detSeven b ∧ detSeven b ≠ 0 := by
  rw [Matrix.det_fin_three]
  cases b <;> decide +kernel

variable {p g : ℕ}

theorem det_ne_zero (hp : (p = 5 ∧ g = 2) ∨ (p = 7 ∧ g = 3)) (b : Branch) :
    (rows p g b).det ≠ 0 := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (atFive b).1.trans_ne (atFive b).2
  · exact (atSeven b).1.trans_ne (atSeven b).2

variable {R K : Type*} [CommRing R] [Field K]

/-- For a DVR use its residue map and the inclusion in its fraction field.
Only injectivity of the inclusion is required. -/
theorem rank_of_reduction (hp : (p = 5 ∧ g = 2) ∨ (p = 7 ∧ g = 3)) (b : Branch)
    (red : R →+* ZMod p) (inc : R →+* K) (hi : Function.Injective inc)
    (A : Matrix (Fin g) (Fin g) R) (hred : red.mapMatrix A = rows p g b) :
    (inc.mapMatrix A).rank = g := by
  have hd : A.det ≠ 0 := by
    intro hz
    apply det_ne_zero hp b
    rw [← hred, ← red.map_det, hz, map_zero]
  have hu : IsUnit (inc.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← inc.map_det, isUnit_iff_ne_zero]
    exact fun h => hd (hi (h.trans (map_zero inc).symm))
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]

/-- The original rows of logarithms may be transformed by arbitrary left
and right matrices over K. In particular denominators in the rescaling
need not be units in R. Only the final transformed rows must be integral. -/
theorem rank_contradiction {m n : ℕ}
    (hp : (p = 5 ∧ g = 2) ∨ (p = 7 ∧ g = 3)) (b : Branch)
    (red : R →+* ZMod p) (inc : R →+* K) (hi : Function.Injective inc)
    (M : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin g) (Fin m) K)
    (C : Matrix (Fin n) (Fin g) K) (A : Matrix (Fin g) (Fin g) R)
    (hsmall : M.rank < g) (hlift : L * M * C = inc.mapMatrix A)
    (hred : red.mapMatrix A = rows p g b) : False := by
  have h := rank_of_reduction hp b red inc hi A hred
  rw [← hlift] at h
  exact hsmall.not_ge (h.ge.trans ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_mul_le_right _ _)))

#print axioms rank_contradiction

/-- Uniform error model before the final row differences. -/
def approximate (c d t : R) (v : Fin g → R) (E : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a j => (c + d * v j) ^ a.val + d ^ (g - 1) * t * E a j

/-- At five the two rows may be known only up to errors divisible by d*t. -/
theorem rank_approx_five (b : Branch)
    (red : R →+* ZMod 5) (inc : R →+* K) (hi : Function.Injective inc)
    (c d t : R) (hd : d ≠ 0) (ht : red t = 0)
    (v : Fin 2 → R) (hv : ∀ j, red (v j) = node b (j.val + 1 : ZMod 5))
    (E : Matrix (Fin 2) (Fin 2) R) :
    (inc.mapMatrix (approximate c d t v E)).rank = 2 := by
  let N := Matrix.of fun (a j : Fin 2) =>
    ![1 + d * t * E 0 j, v j + t * (E 1 j - c * E 0 j)] a
  let T : Matrix (Fin 2) (Fin 2) R := !![1, 0; c, d]
  have hN : red.mapMatrix N = rows 5 2 b := by
    ext a j
    fin_cases a <;> simp [N, rows, ht, hv]
  have hT : (inc.mapMatrix T).det ≠ 0 := by
    rw [← inc.map_det, map_ne_zero_iff inc hi]
    simpa [T, Matrix.det_fin_two] using hd
  have hfac : approximate c d t v E = T * N := by
    ext a j
    fin_cases a <;> simp [approximate, Matrix.mul_apply, Fin.sum_univ_two, T, N]
    ring
  rw [hfac, map_mul, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hT]
  exact rank_of_reduction (.inl ⟨rfl, rfl⟩) b red inc hi N hN

/-- At seven the error threshold becomes d²*t. -/
theorem rank_approx_seven (b : Branch)
    (red : R →+* ZMod 7) (inc : R →+* K) (hi : Function.Injective inc)
    (c d t : R) (hd : d ≠ 0) (ht : red t = 0)
    (v : Fin 3 → R) (hv : ∀ j, red (v j) = node b (j.val + 1 : ZMod 7))
    (E : Matrix (Fin 3) (Fin 3) R) :
    (inc.mapMatrix (approximate c d t v E)).rank = 3 := by
  let N := Matrix.of fun (a j : Fin 3) =>
    ![1 + d^2 * t * E 0 j, v j + d * t * (E 1 j - c * E 0 j),
      v j ^ 2 + t * (E 2 j - 2 * c * E 1 j + c ^ 2 * E 0 j)] a
  let T : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; c, d, 0; c^2, 2*c*d, d^2]
  have hN : red.mapMatrix N = rows 7 3 b := by
    ext a j
    fin_cases a <;> simp [N, rows, ht, hv]
  have hT : (inc.mapMatrix T).det ≠ 0 := by
    rw [← inc.map_det, map_ne_zero_iff inc hi]
    simp [T, Matrix.det_fin_three]
    exact fun h => (mul_ne_zero ((map_ne_zero_iff inc hi).mpr hd)
      (pow_ne_zero 2 ((map_ne_zero_iff inc hi).mpr hd))) (by rw [← map_pow, ← map_mul, h, map_zero])
  have hfac : approximate c d t v E = T * N := by
    ext a j
    fin_cases a <;> simp [approximate, Matrix.mul_apply, Fin.sum_univ_three, T, N] <;> ring
  rw [hfac, map_mul, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hT]
  exact rank_of_reduction (.inr ⟨rfl, rfl⟩) b red inc hi N hN

#print axioms rank_approx_five
#print axioms rank_approx_seven

end StrongFermat.SmallResidues

/-!
# Isolating the two inputs to the Jacobian argument

The upper bound is about three fixed spaces, without a putative solution.
The second input puts the local expansions from a putative solution in
these same spaces, after allowing a right multiplication for column scaling.
Neither geometric assertion is proved here. The contradiction from the
expansions, including precision loss and both residue primes, is checked.
-/

namespace StrongFermat
open SmallResidues

variable {p g : ℕ} {R K : Type*} [CommRing R] [Field K]

structure Chart (p g : ℕ) (R K : Type*) [CommRing R] [Field K] where
  red : R →+* ZMod p
  inc : R →+* K
  injective : Function.Injective inc
  W : Branch → Submodule K (Fin g → K)

/-- In the application W is spanned by the twisted global abelian logs. -/
def RankUpper (D : Chart p g R K) : Prop :=
  ∀ b, Module.finrank K (D.W b) < g

/-- All estimates are before row differencing. The term d^(g-1)*t*E
retains the precision cost of the final differences. -/
def LocalRows (D : Chart p g R K) : Prop :=
  ∀ (x y z : ℤ) (e : ℕ), e ≤ 1 → y ≠ 0 → y.natAbs < x.natAbs →
    x.natAbs.Coprime y.natAbs → x^p-y^p=(x-y)*(p:ℤ)^e*z^p →
    ∃ (b : Branch) (c d t : R) (v : Fin g → R) (E : Matrix (Fin g) (Fin g) R)
      (A C : Matrix (Fin g) (Fin g) K),
    d ≠ 0 ∧ D.red t = 0 ∧ (∀ j, D.red (v j) = node b (j.val + 1 : ZMod p)) ∧
    (∀ i, A.row i ∈ D.W b) ∧ A * C = D.inc.mapMatrix (approximate c d t v E)

theorem small_of_rows (D : Chart p g R K)
    (hp : (p = 5 ∧ g = 2) ∨ (p = 7 ∧ g = 3))
    (hu : RankUpper D) (hl : LocalRows D) : SmallCase p := by
  intro x y z e he hy hlt hc h
  obtain ⟨b,c,d,t,v,E,A,C,hd,ht,hv,hm,ha⟩ := hl x y z e he hy hlt hc h
  have hr : A.rank < g := by
    rw [Matrix.rank_eq_finrank_span_row]
    refine lt_of_le_of_lt (Submodule.finrank_mono ?_) (hu b)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hm i
  have hf : (D.inc.mapMatrix (approximate c d t v E)).rank = g := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rank_approx_five b D.red D.inc D.injective c d t hd ht v hv E
    · exact rank_approx_seven b D.red D.inc D.injective c d t hd ht v hv E
  rw [← ha] at hf
  exact hr.not_ge (hf.ge.trans (Matrix.rank_mul_le_left _ _))

/-- The arithmetic and local linear algebra combined. Inputs remaining are
the numerical height estimate, two global rank bounds and two local
constructions. Use norm_form to see the simpler three-premise version. -/
theorem norm_from_rows {R' K' : Type*} [CommRing R'] [Field K']
    (H : HeightInput)
    (D5 : Chart 5 2 R K) (U5 : RankUpper D5) (L5 : LocalRows D5)
    (D7 : Chart 7 3 R' K') (U7 : RankUpper D7) (L7 : LocalRows D7)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u v z : ℤ} {e : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (h : (∑ i ∈ Finset.range p, u^i*(-v)^(p-1-i)) = (p:ℤ)^e*z^p) :
    z = 1 ∧
      ((e = 0 ∧ u.natAbs + v.natAbs = 1) ∨
       (e = 0 ∧ u = v ∧ u.natAbs = 1) ∨
       (e = 1 ∧ u = -v ∧ u.natAbs = 1)) :=
  norm_form H (small_of_rows D5 (.inl ⟨rfl,rfl⟩) U5 L5)
    (small_of_rows D7 (.inr ⟨rfl,rfl⟩) U7 L7) hp hp5 huv h

end StrongFermat
#print axioms StrongFermat.small_of_rows
#print axioms StrongFermat.norm_from_rows
