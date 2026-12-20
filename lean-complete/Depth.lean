module

public import Primary

@[expose] public section
open NumberField
open scoped NumberField

namespace StrongFermat
noncomputable section

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- Recover a digit from its first nonzero term. -/
theorem first_digit {t a x y : R} {n i j : ℕ}
    (ht : Prime t) (ram : Associated (t^(p-1)) (p:R))
    (h : AtDepth t a n) (hn : 0 < n) (hlt : n < p-1)
    (hi : i < p) (hj : j < p) (hx : t^(n+1) ∣ x-1) (hy : t^(n+1) ∣ y-1)
    (he : (p:R) ∣ a^i*x-a^j*y) : i = j := by
  let q := Ideal.Quotient.mk (Ideal.span {t^(n+1)})
  have hx' : q x = 1 := by rw [← map_one q]; exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)
  have hy' : q y = 1 := by rw [← map_one q]; exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)
  have H : q (a^i*x) = q (a^j*y) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ((pow_dvd_pow _ hlt).trans (ram.dvd.trans he)))
  rw [map_mul,map_mul,hx',hy',mul_one,mul_one,map_pow,map_pow] at H
  exact (depth_root ht ram h hn hlt).pow_inj hi hj H

theorem near_pow {d x : R} (h : d ∣ x - 1) (i : ℕ) : d ∣ x^i - 1 := by
  simpa only [one_pow] using h.trans (sub_dvd_pow_sub_pow x 1 i)

theorem near_mul {d x y : R} (hx : d ∣ x - 1) (hy : d ∣ y - 1) : d ∣ x*y - 1 := by
  rw [show x*y - 1 = (x-1)*y + (y-1) by ring]
  exact dvd_add (hx.mul_right _) hy

/-- Two digits at 5 and three digits at 7 exhaust the available unit classes. -/
theorem depth_criterion {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp : p = 5 ∨ p = 7)
    {t : 𝓞 K} (ht : Prime t) (ram : Associated (t^(p-1)) (p:𝓞 K))
    (a b c : (𝓞 K)ˣ)
    (ha : AtDepth t (a:𝓞 K) 1) (hb : AtDepth t (b:𝓞 K) 2)
    (hc : p = 7 → AtDepth t (c:𝓞 K) 4) :
    (∀ u : (𝓞 K)ˣ, (p:𝓞 K) ∣ (u:𝓞 K)-1 → ∃ w : (𝓞 K)ˣ, w^p = u) ∧
    (∀ u : (𝓞 K)ˣ, ∃ i j k : ℕ, ∃ w : (𝓞 K)ˣ, u = a^i * (b^j*c^k) * w^p) := by
  let d := if p = 7 then p else 1
  let S := Fin p × Fin p × Fin d
  let f : S → (𝓞 K)ˣ := fun i => a^i.1.val * (b^i.2.1.val * c^i.2.2.val)
  have ca (i : Fin d) : t^3 ∣ (c:𝓞 K)^i.val - 1 := by
    by_cases h : p = 7
    · exact near_pow ((pow_dvd_pow _ (show 3 ≤ 4 by decide)).trans (hc h).1) _
    · have h0 : i.val = 0 := by
        have hi : i.val < 1 := i.isLt.trans_le (by simp [d, h])
        omega
      simp [h0]
  have bc (i : S) : t^2 ∣ (b:𝓞 K)^i.2.1.val * (c:𝓞 K)^i.2.2.val - 1 :=
    near_mul (near_pow hb.1 _) ((pow_dvd_pow _ (show 2 ≤ 3 by decide)).trans (ca _))
  suffices hh : (∀ u : (𝓞 K)ˣ, (p:𝓞 K) ∣ (u:𝓞 K)-1 → ∃ w : (𝓞 K)ˣ, w^p = u) ∧
      (∀ u : (𝓞 K)ˣ, ∃ i, ∃ w : (𝓞 K)ˣ, u = f i * w^p) by
    refine ⟨hh.1,fun u => ?_⟩
    obtain ⟨i,w,hw⟩ := hh.2 u
    exact ⟨i.1.val,i.2.1.val,i.2.2.val,w,hw⟩
  refine full_residues (by omega) ht ram (ι := S) ?_ f ?_ ?_ ?_
  · rcases hp with rfl | rfl <;> norm_num [S, d]
  · intro i
    simp only [f, Units.val_mul, Units.val_pow_eq_pow_val]
    exact near_mul (near_pow (by simpa using ha.1) _) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (bc i))
  · intro i j h
    simp only [f, Units.val_mul, Units.val_pow_eq_pow_val] at h
    have e₁ : j.1.val = i.1.val := first_digit ht ram ha (by decide) (by omega)
      j.1.isLt i.1.isLt (bc j) (bc i) h
    rw [e₁, ← mul_sub, (a.isUnit.pow _).dvd_mul_left] at h
    have e₂ : j.2.1.val = i.2.1.val := first_digit ht ram hb (by decide) (by omega)
      j.2.1.isLt i.2.1.isLt (ca _) (ca _) h
    rw [e₂, ← mul_sub, (b.isUnit.pow _).dvd_mul_left] at h
    have e₃ : j.2.2.val = i.2.2.val := by
      have hi := i.2.2.isLt
      have hj := j.2.2.isLt
      by_cases h7 : p = 7
      · simp only [d, ite_eq_left h7] at hi hj
        exact first_digit ht ram (hc h7) (by decide) (by omega) hj hi
          (x := 1) (y := 1) (by simp) (by simp) (by simpa)
      · simp [d,h7] at hi hj
        omega
    exact Prod.ext (Fin.ext e₁.symm) (Prod.ext (Fin.ext e₂.symm) (Fin.ext e₃.symm))
  · have hd : 0 < d := by unfold d; split <;> omega
    exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, hd⟩), by simp [f]⟩

end
end StrongFermat
#print axioms StrongFermat.depth_criterion
