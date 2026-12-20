module

public import FifthProof

@[expose] public section

/-!
Kernel verification of the finite computations, one auxiliary prime at a time.
The small trial-division bound is checked before it is used.
-/
namespace StrongFermat.Certificate.Kernel
open StrongFermat.Sieve.Fifth

def trial (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 129^2) &&
    sweep (fun i => decide (i < 2) || q % i != 0) (min 129 q)

lemma trial_ok {q : ℕ} (h : trial q = true) : q.Prime := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro i hi hu hd
  have ht : i < 129 := lt_of_le_of_lt hu (Nat.sqrt_lt'.mpr h.1.2)
  have hiq := lt_of_le_of_lt hu (Nat.sqrt_lt_self h.1.1)
  have hp := point h.2 (lt_min ht hiq)
  simp [Nat.mod_eq_zero_of_dvd hd, Nat.not_lt.mpr hi] at hp

def poly (E : Evidence) := pad E.coeffs E.content E.zeros

def quick (S : Step) (c : ℤ) (f : List ℤ) : Bool :=
  let v := reduce (S.q^S.m) f
  trial S.q && S.method.ok S.q c && infTest S.q S.m f &&
    sweep (fun t => S.method.reject S.q c t || localTest S.q t S.m v) S.q

lemma quick_ok {S : Step} {c : ℤ} {f : List ℤ} (h : quick S c f = true) :
    S.test c f = true := by
  simp only [quick,Step.test,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨trial_ok h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩

def row (test : Step → ℤ → List ℤ → Bool) (E : Evidence) (c : ℤ) (i : ℕ) :=
  E.tests[i]?.any fun S => test S c (poly E)

def Span (E : Evidence) (c : ℤ) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ S, E.tests[i]? = some S → S.test c (poly E) = true

theorem single {test : Step → ℤ → List ℤ → Bool}
    (correct : ∀ {S c f}, test S c f = true → S.test c f = true)
    {E : Evidence} {c : ℤ} {i : ℕ} (h : row test E c i = true) : Span E c i (i+1) := by
  intro j hj hu S hs
  obtain rfl : i = j := by omega
  unfold row at h
  rw [hs] at h
  exact correct h

theorem join {E : Evidence} {c : ℤ} {i j k : ℕ}
    (h : Span E c i j) (g : Span E c j k) : Span E c i k := by
  intro l hl hu
  by_cases hh : l < j
  · exact h l hl hh
  · exact g l (by omega) hu

theorem quick_row {E : Evidence} {c : ℤ} {i : ℕ} (h : row quick E c i = true) :
    Span E c i (i+1) := single quick_ok h

end StrongFermat.Certificate.Kernel
