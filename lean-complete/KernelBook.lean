module

public import KernelFast

@[expose] public section
namespace StrongFermat.Certificate.Kernel

/-- Everything except the row proofs. The product and coprimality tests
are the same as in gather. -/
def book (n : ℕ) : List Step → ℕ × Bool
  | [] => (25^n, true)
  | S::L =>
    let g := book n L
    let j := S.q^S.m
    (j*g.1,g.2 && j.gcd g.1 == 1)

lemma book_ok {n : ℕ} {f : List ℤ} {c : ℤ} {L : List Step}
    (hinf : infTest 25 n f = true)
    (steps : ∀ i, i < L.length → ∀ S, L[i]? = some S → S.test c f = true)
    (h : (book n L).2 = true) :
    gather c f n L = ((book n L).1,true) := by
  induction L with
  | nil => simp [gather,book,hinf]
  | cons S L ih =>
    simp only [book,Bool.and_eq_true,beq_iff_eq] at h
    have top := steps 0 (by simp) S (by simp)
    have tail := ih (fun i hi T ht => steps (i+1) (by simpa using hi) T
      (by simpa using ht)) h.1
    simp [book,gather,tail,top,h.2]

def side (E : Evidence) (H : ℕ) : Bool :=
  let f := poly E
  let g := book E.degree E.tests
  trial E.witness && E.content != 0 && decide (f.length ≤ E.degree+1) &&
    noRoot E.witness E.coeffs && infTest 25 E.degree f && g.2 &&
    decide (weight f * H^E.degree < g.1)

theorem finish {E : Evidence} {c : ℤ} {H N : ℕ}
    (span : Span E c 0 N) (len : E.tests.length = N) (ok : side E H = true) :
    E.valid c H = true := by
  simp only [side,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hw,hc⟩,hl⟩,hz⟩,hinf⟩,hg⟩,hb⟩ := ok
  have g := book_ok (c:=c) hinf (fun i hi => span i (Nat.zero_le _) (len ▸ hi)) hg
  simp only [Evidence.valid,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  unfold poly at g
  rw [g]
  exact ⟨⟨⟨⟨⟨trial_ok hw,hc⟩,hl⟩,hz⟩,rfl⟩,hb⟩

end StrongFermat.Certificate.Kernel
#print axioms StrongFermat.Certificate.Kernel.finish
