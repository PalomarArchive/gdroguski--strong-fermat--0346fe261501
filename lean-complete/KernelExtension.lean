module

public import KernelFast

@[expose] public section
namespace StrongFermat.Certificate.Kernel
open StrongFermat.Sieve.Fifth

/-- Natural-number coordinates for the four-dimensional finite algebra. -/
structure Coeff where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Coeff
def read (q : ℕ) (z : ℤ) := (z % (q:ℤ)).toNat

def pack (q : ℕ) (x : Quad) := mk (read q x.a) (read q x.b) (read q x.c) (read q x.d)

/-- The extra multiple of q keeps natural subtraction exact. -/
def cut (q v n : ℕ) := Nat.mod (Nat.sub (Nat.add n (Nat.mul q v)) v) q

def mul (q : ℕ) (x y : Coeff) : Coeff :=
  let v := Nat.add (Nat.add (Nat.mul x.b y.d) (Nat.mul x.c y.c)) (Nat.mul x.d y.b)
  ⟨cut q v (Nat.add (Nat.add (Nat.mul x.a y.a) (Nat.mul x.c y.d)) (Nat.mul x.d y.c)),
   cut q v (Nat.add (Nat.add (Nat.mul x.a y.b) (Nat.mul x.b y.a)) (Nat.mul x.d y.d)),
   cut q v (Nat.add (Nat.add (Nat.mul x.a y.c) (Nat.mul x.b y.b)) (Nat.mul x.c y.a)),
   cut q v (Nat.add (Nat.add (Nat.add (Nat.mul x.a y.d) (Nat.mul x.b y.c)) (Nat.mul x.c y.b))
     (Nat.mul x.d y.a))⟩

lemma mul_spec (q : ℕ) (x y : Coeff) : mul q x y =
  let v := x.b*y.d + x.c*y.c + x.d*y.b
  mk (cut q v (x.a*y.a+x.c*y.d+x.d*y.c))
    (cut q v (x.a*y.b+x.b*y.a+x.d*y.d))
    (cut q v (x.a*y.c+x.b*y.b+x.c*y.a))
    (cut q v (x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a)) := rfl

def power (q : ℕ) (x : Coeff) (n : ℕ) : ℕ → Coeff
  | 0 => ⟨1,0,0,0⟩
  | k+1 =>
    let p := power q x (n/2) k
    let u := mul q p p
    if n%2 == 0 then u else mul q x u

def equal (x y : Coeff) : Bool :=
  x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d

def check (c : ℤ) (q e k t : ℕ) : Bool :=
  let u := pack q (numerator c t)
  let v := pack q (denominator c)
  equal (power q u (e+1) k) (mul q u (power q v e k))

variable {q : ℕ}

lemma read_cast [NeZero q] (z : ℤ) : (read q z : ZMod q) = z := by
  have H := Int.emod_nonneg z (by exact_mod_cast NeZero.ne q : (q:ℤ) ≠ 0)
  rw [read,←Int.cast_natCast,Int.toNat_of_nonneg H,CharP.intCast_eq_intCast (ZMod q) q]
  exact Int.emod_emod _ _

lemma cut_ok [NeZero q] (n v : ℕ) {a b : ℤ}
    (hn : (n:ZMod q) = a) (hv : (v:ZMod q) = b) :
    cut q v n = read q ((a-b) % (q:ℤ)) := by
  have hvq : v ≤ n+q*v := by
    have H := Nat.mul_le_mul_right v (show 1 ≤ q from NeZero.pos q)
    omega
  have H : ((↑(n+q*v-v:ℕ):ℤ) % (q:ℤ)) = (a-b) % (q:ℤ) := by
    change (↑(n+q*v-v:ℕ):ℤ) ≡ a-b [ZMOD (q:ℤ)]
    rw [← CharP.intCast_eq_intCast (ZMod q) q,Int.cast_natCast,Nat.cast_sub hvq,
      Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,hn,hv,Int.cast_sub]
  rw [read,Int.emod_emod,← H,← Int.natCast_emod,Int.toNat_natCast]
  rfl

set_option maxHeartbeats 600000 in
lemma pack_mul [NeZero q] (x y : Quad) :
    pack q (Quad.times q x y) = mul q (pack q x) (pack q y) := by
  rw [mul_spec]
  unfold pack Quad.times
  dsimp only
  congr 1 <;> symm <;> apply cut_ok <;>
    simp only [Nat.cast_add,Nat.cast_mul,read_cast,Int.cast_add,Int.cast_mul]

lemma pack_one (hq : 1 < q) : pack q Quad.one = ⟨1,0,0,0⟩ := by
  have h : (1:ℤ) % q = 1 := Int.emod_eq_of_lt (by decide) (by exact_mod_cast hq)
  simp [pack,read,Quad.one,h]

lemma pack_power (hq : 1 < q) (x : Quad) (n k : ℕ) :
    pack q (Quad.power q x n k) = power q (pack q x) n k := by
  have : NeZero q := ⟨by omega⟩
  induction k generalizing n with
  | zero => exact pack_one hq
  | succ k ih =>
    rw [power,Quad.power]
    split <;> simp only [pack_mul,ih]

lemma check_ok {c : ℤ} {e k t : ℕ} (hq : 1 < q) (h : passes c q e k t = true) :
    check c q e k t = true := by
  have : NeZero q := ⟨by omega⟩
  have eq (x y : Quad) (H : Quad.same q x y = true) : pack q x = pack q y := by
    simp only [Quad.same,Bool.and_eq_true,beq_iff_eq] at H
    simp only [pack,read,H.1.1.1,H.1.1.2,H.1.2,H.2]
  unfold passes at h
  have H := eq _ _ h
  rw [pack_mul,pack_power hq,pack_power hq] at H
  simp [check,H,equal]
end Coeff

def reject (M : Method) (q : ℕ) (c : ℤ) (t : ℕ) : Bool :=
  match M with
  | .primeField R => R.rejects q t
  | .extension _ e k => !(Coeff.check c q e k t)

lemma reject_ok {M : Method} {q t : ℕ} {c : ℤ} (hq : 1 < q) (h : reject M q c t = true) :
    M.reject q c t = true := by
  cases M with
  | primeField R => exact h
  | extension b e k =>
    have hh := Coeff.check_ok (c:=c) (e:=e) (k:=k) (t:=t) hq
    change (!passes c q e k t) = true
    simp only [reject, Bool.not_eq_true'] at h
    cases hp : passes c q e k t with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (h.symm.trans (hh hp)))

def extension (S : Step) (c : ℤ) (f : List ℤ) : Bool :=
  let v := reduce (S.q^S.m) f
  trial S.q && S.method.ok S.q c && infTest S.q S.m f &&
    sweep (fun t => reject S.method S.q c t || localTest S.q t S.m v) S.q

lemma all_of_point {n : ℕ} {g : ℕ → Bool} (h : ∀ i < n, g i = true) :
    sweep g n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sweep,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

lemma extension_ok {S : Step} {c : ℤ} {f : List ℤ} (h : extension S c f = true) :
    S.test c f = true := by
  apply quick_ok
  simp only [quick,extension,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,all_of_point ?_⟩
  intro i hi
  have H := point h.2 hi
  simp only [Bool.or_eq_true] at H ⊢
  exact H.imp_left (reject_ok (trial_ok h.1.1.1).one_lt)

theorem extension_row {E : Evidence} {c : ℤ} {i : ℕ} (h : row extension E c i = true) :
    Span E c i (i+1) := single extension_ok h
end StrongFermat.Certificate.Kernel
