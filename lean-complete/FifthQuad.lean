module

public import FiveFactors
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
namespace StrongFermat.Certificate

/-- Arithmetic modulo q and 1+T+T²+T³+T⁴, using ordinary integers. -/
structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Quad
def times (q : ℕ) (x y : Quad) : Quad :=
  let v := x.b*y.d + x.c*y.c + x.d*y.b
  ⟨(x.a*y.a+x.c*y.d+x.d*y.c-v)%q,
   (x.a*y.b+x.b*y.a+x.d*y.d-v)%q,
   (x.a*y.c+x.b*y.b+x.c*y.a-v)%q,
   (x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a-v)%q⟩

def one : Quad := ⟨1,0,0,0⟩

def power (q : ℕ) (x : Quad) (n : ℕ) : ℕ → Quad
  | 0 => one
  | k+1 =>
    let p := power q x (n/2) k
    let u := times q p p
    if n%2 == 0 then u else times q x u

def same (q : ℕ) (x y : Quad) : Bool :=
  x.a % q == y.a % q && x.b % q == y.b % q &&
  x.c % q == y.c % q && x.d % q == y.d % q

variable {F : Type} [Field F]

def ev (x : Quad) (s : F) := (x.a:F)+x.b*s+x.c*s^2+x.d*s^3

variable {q : ℕ} [CharP F q] {s : F}

lemma cast_remainder (q : ℕ) [CharP F q] (z : ℤ) :
    ((z%(q:ℤ):ℤ):F) = z := by
  rw [CharP.intCast_eq_intCast F q]
  exact Int.emod_emod _ _

set_option maxHeartbeats 800000 in
lemma times_ok (q : ℕ) [CharP F q] (hs : IsPrimitiveRoot s 5) (x y : Quad) :
    (times q x y).ev s = x.ev s * y.ev s := by
  simp only [times,ev,cast_remainder]
  push_cast
  linear_combination
    -(x.b*y.d + x.c*y.c + x.d*y.b : F) * Five.fivesum hs -
    (x.c*y.d+x.d*y.c+x.d*y.d*s : F) * hs.pow_eq_one

lemma power_ok (q : ℕ) [CharP F q] (hs : IsPrimitiveRoot s 5) (x : Quad) (n k : ℕ)
    (hn : n < 2^k) : (power q x n k).ev s = (x.ev s)^n := by
  induction k generalizing n with
  | zero =>
    rw [show n = 0 by simpa using hn]
    simp [power,one,ev]
  | succ k ih =>
    rw [pow_succ] at hn
    have hh := ih (n/2) (by omega)
    rw [power]
    split <;> rename_i h
    · simp only [times_ok q hs,hh,← pow_add]
      congr 1
      simp only [beq_iff_eq] at h
      omega
    · simp only [times_ok q hs,hh,← pow_add,← pow_succ']
      congr 1
      simp only [beq_iff_eq] at h
      omega

lemma cubic {a b c d : F} (hs : IsPrimitiveRoot s 5)
    (h : ∀ t : F, IsPrimitiveRoot t 5 → a+b*t+c*t^2+d*t^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h1 := h s hs
  have h2 := h _ (Five.at_two hs)
  have h3 := h _ (Five.at_three hs)
  have h4 := h _ (hs.pow_of_coprime 4 (by decide))
  have distinct (i j : ℕ) (hi : i < j) (hj : j < 5) : s^i - s^j ≠ 0 :=
    sub_ne_zero.mpr (fun he => hi.ne (hs.pow_inj (by omega) hj he))
  have diff (x y : F) (hn : x-y ≠ 0)
      (hx : a+b*x+c*x^2+d*x^3=0) (hy : a+b*y+c*y^2+d*y^3=0) :
      b+c*(x+y)+d*(x^2+x*y+y^2)=0 := by
    apply mul_left_cancel₀ hn
    linear_combination hx-hy
  have h21 := diff _ _ (by simpa using distinct 1 2 (by decide) (by decide)) h1 h2
  have h31 := diff _ _ (by simpa using distinct 1 3 (by decide) (by decide)) h1 h3
  have h41 := diff _ _ (by simpa using distinct 1 4 (by decide) (by decide)) h1 h4
  have dif2 (x y : F) (hn : x-y ≠ 0)
      (hx : b+c*(s+x)+d*(s^2+s*x+x^2)=0) (hy : b+c*(s+y)+d*(s^2+s*y+y^2)=0) :
      c+d*(s+x+y)=0 := by
    apply mul_left_cancel₀ hn
    linear_combination hx-hy
  have h23 := dif2 _ _ (distinct 2 3 (by decide) (by decide)) h21 h31
  have h24 := dif2 _ _ (distinct 2 4 (by decide) (by decide)) h21 h41
  have hd : d=0 := by
    apply mul_left_cancel₀ (distinct 3 4 (by decide) (by decide))
    linear_combination h23 - h24
  subst d
  simp at h23
  subst c
  simp at h21
  subst b
  simpa using h1

lemma same_ok (q : ℕ) [CharP F q] (hs : IsPrimitiveRoot s 5) (x y : Quad)
    (h : ∀ t : F, IsPrimitiveRoot t 5 → x.ev t = y.ev t) : same q x y = true := by
  have H := cubic (a:=(x.a:F)-y.a) (b:=(x.b:F)-y.b)
    (c:=(x.c:F)-y.c) (d:=(x.d:F)-y.d) hs (by
      intro t ht
      have hh := h t ht
      unfold ev at hh
      linear_combination hh)
  simp only [sub_eq_zero,CharP.intCast_eq_intCast F q] at H
  simp only [same,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨H.1,H.2.1⟩,H.2.2.1⟩,H.2.2.2⟩
end Quad
end StrongFermat.Certificate
