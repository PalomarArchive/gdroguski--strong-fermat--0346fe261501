module

public import FifthNonsplit

@[expose] public section
open StrongFermat.Sieve.Fifth
namespace StrongFermat.Certificate

inductive Method where
  | primeField (R : SplitRow)
  | extension (b e k : ℕ)

def Method.ok (M : Method) (q : ℕ) (c : ℤ) : Bool :=
  match M with
  | .primeField R => R.ok q c
  | .extension b e k => b != 0 && 5*e == q^b-1 && e%(q-1) == 0 && decide (e+1 < 2^k)

def Method.reject (M : Method) (q : ℕ) (c : ℤ) (t : ℕ) : Bool :=
  match M with
  | .primeField R => R.rejects q t
  | .extension _ e k => !(passes c q e k t)

lemma Method.sound {c a d : ℤ} {q t : ℕ} [Fact q.Prime] (M : Method)
    (ch : Chart c a d) (hd : ¬ (q:ℤ) ∣ d) (ht : (q:ℤ) ∣ a-t*d)
    (hok : M.ok q c = true) : M.reject q c t ≠ true := by
  cases M with
  | primeField R => exact split_sound ch hd ht R hok
  | extension b e k =>
    simp only [Method.ok,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hb,he⟩,hm⟩,hk⟩ := hok
    have H := nonsplit_sound ch hd ht hb he (Nat.dvd_of_mod_eq_zero hm) hk
    simp [Method.reject,H]

structure Step where
  q : ℕ
  m : ℕ
  method : Method

def Step.test (S : Step) (c : ℤ) (f : List ℤ) : Bool :=
  let v := reduce (S.q^S.m) f
  decide S.q.Prime && S.method.ok S.q c && infTest S.q S.m f &&
    sweep (fun t => S.method.reject S.q c t || localTest S.q t S.m v) S.q

lemma Step.sound {c a d : ℤ} (S : Step) (ch : Chart c a d) (f : List ℤ)
    (h : S.test c f = true) : S.q^S.m ∣ (form a d f).natAbs := by
  simp only [Step.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hok⟩,hi⟩,hs⟩ := h
  have : Fact S.q.Prime := ⟨hp⟩
  apply Int.natCast_dvd.mp
  by_cases hd : (S.q:ℤ) ∣ d
  · rw [Nat.cast_pow]
    exact inf_sound hi hd
  obtain ⟨t,ht,ht'⟩ := residue (a:=a) hd
  have H := point hs ht
  simp only [Bool.or_eq_true] at H
  have hv := local_sound (H.resolve_left (S.method.sound ch hd ht' hok)) ht'
  have hc := form_reduce (S.q^S.m) f a d
  rw [Nat.cast_pow] at hc ⊢
  exact (dvd_sub_left hv).mp hc

/-- Aggregate the local divisors, checking coprimality at every multiplication. -/
def gather (c : ℤ) (f : List ℤ) (n : ℕ) : List Step → ℕ × Bool
  | [] => (25^n, infTest 25 n f)
  | S::L =>
    let g := gather c f n L
    let j := S.q^S.m
    (j*g.1,g.2 && j.gcd g.1 == 1 && S.test c f)

lemma gather_sound {c a d : ℤ} (ch : Chart c a d) (hd : (25:ℤ) ∣ d) (f : List ℤ)
    (n : ℕ) (L : List Step) (h : (gather c f n L).2 = true) :
    (gather c f n L).1 ∣ (form a d f).natAbs := by
  induction L with
  | nil =>
    apply Int.natCast_dvd.mp
    change ((25^n:ℕ):ℤ) ∣ form a d f
    rw [Nat.cast_pow]
    exact inf_sound (q:=25) h (by simpa using hd)
  | cons S L ih =>
    simp only [gather,Bool.and_eq_true,beq_iff_eq] at h ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1.2 (S.sound ch f h.2) (ih h.1.1)

structure Evidence where
  witness : ℕ
  content : ℤ
  degree : ℕ
  zeros : ℕ
  coeffs : List ℤ
  tests : List Step

def Evidence.valid (E : Evidence) (c : ℤ) (H : ℕ) : Bool :=
  let f := pad E.coeffs E.content E.zeros
  let g := gather c f E.degree E.tests
  decide E.witness.Prime && E.content != 0 && decide (f.length ≤ E.degree+1) &&
    noRoot E.witness E.coeffs && g.2 && decide (weight f * H^E.degree < g.1)

theorem Evidence.excludes {c a d : ℤ} {H : ℕ} (E : Evidence) (ok : E.valid c H = true)
    (ch : Chart c a d) (hd : (25:ℤ) ∣ d) (hne : d ≠ 0) (cop : a.natAbs.Coprime d.natAbs)
    (ba : a.natAbs ≤ H) (bd : d.natAbs ≤ H) : False := by
  simp only [Evidence.valid,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hr,hc⟩,hl⟩,hz⟩,hs⟩,hb⟩ := ok
  let f := pad E.coeffs E.content E.zeros
  have hn : form a d f ≠ 0 := by
    unfold f
    rw [form_pad]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hne)) (root_sound hr hz cop)
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (gather_sound ch hd f E.degree E.tests hs)
  have upper := form_bound f a d H ba bd E.degree (by omega) hl
  exact (not_lt.mpr lower) (lt_of_le_of_lt upper hb)

end StrongFermat.Certificate
#print axioms StrongFermat.Certificate.Evidence.excludes
