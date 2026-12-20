module

public import PowerCases
public import SelectiveGlobal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

open Finset Polynomial
namespace StrongFermat.Five
noncomputable section

/-- Original equation plus a chosen ordering, after cancelling x-y. -/
structure Data where
  x : ℤ
  y : ℤ
  z : ℤ
  e : ℕ
  he : e ≤ 1
  hy : y ≠ 0
  lt : y.natAbs < x.natAbs
  cop : x.natAbs.Coprime y.natAbs
  eq : (∑ i ∈ range 5, x^i * y^(5-1-i)) = (5:ℤ)^e*z^5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [Field K] [CharZero K]
variable (D : Data)

/-- Normalized primitive factors, each of norm z⁵. -/
def A (r : K) := ((D.x : K)-D.y*r)/(1-r)^D.e
def B (r : K) := ((1+r^4)*(1+r)^D.e)* A D (r^2)
def C (r : K) := (-r^4 * (1+r+r^2)^D.e) * A D (r^3)

omit [CharZero K] in
theorem fivesum {r : K} (hr : IsPrimitiveRoot r 5) : 1+r+r^2+r^3+r^4 = 0 := by
  have H := geom_sum_mul r 5
  rw [hr.pow_eq_one,sub_self] at H
  have he := (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (hr.ne_one (by decide)))
  simpa [sum_range_succ] using he

omit [CharZero K] in
theorem at_two {r : K} (hr : IsPrimitiveRoot r 5) : IsPrimitiveRoot (r^2) 5 :=
  hr.pow_of_coprime 2 (by decide)

omit [CharZero K] in
theorem at_three {r : K} (hr : IsPrimitiveRoot r 5) : IsPrimitiveRoot (r^3) 5 :=
  hr.pow_of_coprime 3 (by decide)

omit [CharZero K] in
theorem triple {r : K} (hr : IsPrimitiveRoot r 5) : A D r - B D r = C D r := by
  obtain ⟨h2,h3⟩ := cyclo_units hr (by decide)
  have he1 : 1-r ≠ 0 := sub_ne_zero.mpr (hr.ne_one (by decide)).symm
  have h2' := h2.ne_zero
  have h3' := h3.ne_zero
  have h5 := hr.pow_eq_one
  unfold B C A
  rw [show 1-r^2 = (1-r)*(1+r) by ring, show 1-r^3=(1-r)*(1+r+r^2) by ring,
      mul_pow,mul_pow]
  rw [show (1+r^4)*(1+r)^D.e * (((D.x:K)-D.y*r^2)/((1-r)^D.e*(1+r)^D.e)) =
      (1+r^4)*((D.x:K)-D.y*r^2)/(1-r)^D.e by field_simp]
  rw [show -r^4*(1+r+r^2)^D.e * (((D.x:K)-D.y*r^3)/((1-r)^D.e*(1+r+r^2)^D.e)) =
      -r^4*((D.x:K)-D.y*r^3)/(1-r)^D.e by field_simp]
  rw [← sub_div]
  congr 1
  linear_combination ((D.y:K)*r*(1-r))*h5

theorem nz {r : K} (hr : IsPrimitiveRoot r 5) : A D r ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) (pow_ne_zero _ (sub_ne_zero.mpr (hr.ne_one (by decide)).symm))
  intro e
  have he := congrArg (· ^ 5) e
  rw [mul_pow, hr.pow_eq_one, mul_one] at he
  have hx : D.x=D.y := (by decide : Odd 5).pow_inj.mp (by exact_mod_cast he)
  exact D.lt.ne (congrArg Int.natAbs hx.symm)

theorem nzB {r : K} (hr : IsPrimitiveRoot r 5) : B D r ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (cyclo_units (hr.pow_of_coprime 4 (by decide)) (by decide)).1.ne_zero
    (pow_ne_zero _ (cyclo_units hr (by decide)).1.ne_zero)) (nz D (at_two hr))

theorem nzC {r : K} (hr : IsPrimitiveRoot r 5) : C D r ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hr.ne_zero (by decide))))
    (pow_ne_zero _ (cyclo_units hr (by decide)).2.ne_zero)) (nz D (at_three hr))

theorem prod_A {r : K} (hr : IsPrimitiveRoot r 5) :
    A D r * A D (r^2) * A D (r^3) * A D (r^4) = (D.z:K)^5 := by
  have h := fivesum hr
  have H (x y : K) : (x-y*r)*(x-y*r^2)*(x-y*r^3)*(x-y*r^4) =
      ∑ i ∈ range 5, x^i*y^(5-1-i) := by
    norm_num [sum_range_succ]
    linear_combination (r^6*y^4+r^5*(-x*y^3-y^4)+r^3*x^2*y^2+
      r*(x^2*y^2+x*y^3+y^4)-x^3*y-x^2*y^2-x*y^3-y^4)*h
  have ha := H D.x D.y
  have hb : (1-r)*(1-r^2)*(1-r^3)*(1-r^4) = 5 := by
    simpa [sum_range_succ] using H 1 1
  have he : (∑ i ∈ range 5, (D.x:K)^i*D.y^(5-1-i)) = (5:K)^D.e*D.z^5 := by
    exact_mod_cast D.eq
  unfold A
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,ha,he,
      ← mul_pow,← mul_pow,← mul_pow,hb]
  field_simp

theorem nzZ : D.z ≠ 0 := by
  intro he
  have hh := D.eq
  rw [he, zero_pow (by decide : 5 ≠ 0), mul_zero] at hh
  have hxy := geom_sum₂_mul D.x D.y 5
  rw [hh,zero_mul,eq_comm,sub_eq_zero] at hxy
  exact D.lt.ne (congrArg Int.natAbs ((by decide : Odd 5).pow_inj.mp hxy).symm)

theorem no5 : ¬5 ∣ D.z.natAbs := by
  have h := no_p_div_z (p := 5) (by decide) D.cop D.eq
  have hp := Nat.prime_iff_prime_int.mp (show Nat.Prime 5 by decide)
  exact fun h5 => hp.not_isUnit (h.symm.isUnit_of_dvd (Int.natCast_dvd.mpr h5))

theorem A_poly {r : K} (hr : IsPrimitiveRoot r 5) (he : D.e = 1)
    {m : ℤ} (hm : D.x-D.y = 5*m) :
    A D r = D.y + (m:K)*(1+(1+r)+(1+r+r^2)+(1+r+r^2+r^3)) := by
  rw [A,he,pow_one,div_eq_iff (sub_ne_zero.mpr (hr.ne_one (by decide)).symm)]
  have heq : (D.x:K)-D.y=5*(m:K) := by exact_mod_cast hm
  linear_combination heq + (m:K)*(fivesum hr)

end
end StrongFermat.Five
