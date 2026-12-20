module

public import FifthForm

@[expose] public section
open StrongFermat.Sieve.Fifth
namespace StrongFermat.Certificate

def noRoot (r : ℕ) (f : List ℤ) : Bool :=
  let v := reduce r f
  (form 1 0 v).natAbs % r != 0 &&
    sweep (fun t => ((syn t v).headD 0).natAbs % r != 0) r

lemma leading {a d : ℤ} {q : ℕ} (f : List ℤ) (hd : (q:ℤ) ∣ d) :
    (q:ℤ) ∣ form a d f - a^(f.length-1) * form 1 0 f := by
  induction f with
  | nil => simp [form]
  | cons c f ih =>
    cases f with
    | nil => simp [form]
    | cons b g =>
      rw [form, show form 1 0 (c::b::g) = form 1 0 (b::g) by simp [form]]
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [pow_succ' a, mul_assoc,add_sub_assoc,←mul_sub]
      exact dvd_add (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by omega))) _)
        (dvd_mul_of_dvd_right ih _)

lemma residue {q : ℕ} [Fact q.Prime] {a d : ℤ} (hd : ¬ (q:ℤ) ∣ d) :
    ∃ t : ℕ, t < q ∧ (q:ℤ) ∣ a-t*d := by
  have hd' : (d:ZMod q) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨((a:ZMod q)/d).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,div_mul_cancel₀ _ hd',
      sub_self]

theorem root_sound {r : ℕ} (pr : r.Prime) {f : List ℤ}
    (h : noRoot r f = true) {a d : ℤ} (cop : a.natAbs.Coprime d.natAbs) :
    form a d f ≠ 0 := by
  have : Fact r.Prime := ⟨pr⟩
  have pr' := Nat.prime_iff_prime_int.mp pr
  intro he
  let v := reduce r f
  have hv : (r:ℤ) ∣ form a d v := by
    have H := form_reduce r f a d
    rwa [he,zero_sub,dvd_neg] at H
  simp only [noRoot,Bool.and_eq_true,bne_iff_ne] at h
  by_cases hd : (r:ℤ) ∣ d
  · have hn : ¬ (r:ℤ) ∣ a := by
      intro ha
      exact pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp ha)
        (Int.natCast_dvd.mp hd))
    have hc := (dvd_sub_right hv).mp (leading (a:=a) v hd)
    have h0 := (pr'.dvd_or_dvd hc).resolve_left (mt pr'.dvd_of_dvd_pow hn)
    exact h.1 (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp h0))
  · obtain ⟨t,ht,ht'⟩ := residue (a:=a) hd
    have H := point h.2 ht
    rw [bne_iff_ne] at H
    rw [syn_id a d t v] at hv
    have h0 := (dvd_add_left (dvd_mul_of_dvd_left ht' _)).mp hv
    have h1 := (pr'.dvd_or_dvd h0).resolve_right (mt pr'.dvd_of_dvd_pow hd)
    exact H (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp h1))

def pad (f : List ℤ) (m : ℤ) (k : ℕ) : List ℤ :=
  f.map (m * ·) ++ List.replicate k 0

lemma form_pad (f : List ℤ) (m a d : ℤ) (k : ℕ) :
    form a d (pad f m k) = m * d^k * form a d f := by
  induction f with
  | nil =>
    simp only [pad,List.map_nil,List.nil_append,form,mul_zero]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,form,ih]
  | cons c f ih =>
    rw [show pad (c::f) m k = m*c :: pad f m k from rfl,form,ih,form,
        show (pad f m k).length=f.length+k by simp [pad],pow_add]
    ring
end StrongFermat.Certificate
