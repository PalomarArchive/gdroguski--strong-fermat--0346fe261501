module

public import FiveTests

@[expose] public section
namespace StrongFermat.Certificate

/-- Ascending coefficients. An extra final zero multiplies the binary form by d. -/
def form (a d : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::f => c*d^f.length + a*form a d f

def weight : List ℤ → ℕ
  | [] => 0
  | c::f => c.natAbs + weight f

lemma form_bound (f : List ℤ) (a d : ℤ) (H : ℕ) (ha : a.natAbs ≤ H) (hd : d.natAbs ≤ H)
    (n : ℕ) (hpos : 0 < H) (hn : f.length ≤ n+1) : (form a d f).natAbs ≤ weight f * H^n := by
  induction f generalizing n with
  | nil => simp [form,weight]
  | cons c f ih =>
    rw [List.length_cons] at hn
    rw [form,weight,add_mul]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul]
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hd _).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      · cases n with
        | zero =>
          obtain rfl : f = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [form]
        | succ k =>
          rw [pow_succ',← mul_assoc, mul_comm (weight f), mul_assoc]
          exact Nat.mul_le_mul ha (ih k (by omega))

def infTest (q m : ℕ) : List ℤ → Bool
  | [] => true
  | c::f => c.natAbs % q^(m-f.length) == 0 && infTest q m f

lemma inf_sound {q m : ℕ} {a d : ℤ} {f : List ℤ} (h : infTest q m f = true)
    (hd : (q:ℤ) ∣ d) : (q:ℤ)^m ∣ form a d f := by
  induction f with
  | nil => simp [form]
  | cons c f ih =>
    simp only [infTest,Bool.and_eq_true,beq_iff_eq] at h
    have hc : (q:ℤ)^(m-f.length) ∣ c := by
      exact_mod_cast Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h.1)
    rw [form]
    refine dvd_add ?_ (dvd_mul_of_dvd_right (ih h.2) a)
    have H := mul_dvd_mul hc (pow_dvd_pow_of_dvd hd f.length)
    rw [←pow_add] at H
    exact (pow_dvd_pow _ (show m ≤ m-f.length+f.length by omega)).trans H

/-- One step of synthetic division at t, with the remainder at the head. -/
def syn (t : ℤ) : List ℤ → List ℤ
  | [] => []
  | c::f => let g := syn t f
            (c+t*g.headD 0)::g

theorem syn_length (t : ℤ) (f : List ℤ) : (syn t f).length = f.length := by
  induction f <;> simp_all [syn]

theorem syn_id (a d t : ℤ) (f : List ℤ) :
    form a d f = (syn t f).headD 0*d^(f.length-1) +
      (a-t*d)*form a d (syn t f).tail := by
  induction f with
  | nil => simp [syn,form]
  | cons c f ih =>
    cases f with
    | nil => simp [syn,form]
    | cons b g =>
      rw [form,ih]
      simp only [syn,List.tail_cons,List.headD_cons,form,List.length_cons,Nat.add_sub_cancel,
        syn_length,pow_succ]
      ring

def localTest (q : ℕ) (t : ℤ) : ℕ → List ℤ → Bool
  | 0, _ => true
  | m+1, f => let s := syn t f
              (s.headD 0).natAbs % q^(m+1) == 0 && localTest q t m s.tail

theorem local_sound {q m : ℕ} {t a d : ℤ} {f : List ℤ}
    (h : localTest q t m f = true) (hdiv : (q:ℤ) ∣ a-t*d) :
    (q:ℤ)^m ∣ form a d f := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    simp only [localTest,Bool.and_eq_true,beq_iff_eq] at h
    have hc : (q:ℤ)^(m+1) ∣ (syn t f).headD 0 := by
      exact_mod_cast Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h.1)
    rw [syn_id a d t f]
    exact dvd_add (dvd_mul_of_dvd_left hc _) (by
      rw [pow_succ']; exact mul_dvd_mul hdiv (ih h.2))

def reduce (n : ℕ) (f : List ℤ) := f.map fun z => z % (n:ℤ)

lemma form_reduce (n : ℕ) (f : List ℤ) (a d : ℤ) :
    (n:ℤ) ∣ form a d f - form a d (reduce n f) := by
  induction f with
  | nil => simp [form,reduce]
  | cons c f ih =>
    rw [show reduce n (c::f) = c%(n:ℤ)::reduce n f from rfl,form,form,
        show (reduce n f).length = f.length by simp [reduce]]
    rw [add_sub_add_comm,← sub_mul,← mul_sub]
    refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_right ih _)
    rw [Int.emod_def]
    ring_nf
    exact dvd_mul_right _ _

end StrongFermat.Certificate
