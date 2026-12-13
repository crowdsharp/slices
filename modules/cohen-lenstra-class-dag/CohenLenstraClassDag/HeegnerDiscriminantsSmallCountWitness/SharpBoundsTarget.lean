import CohenLenstraClassDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CohenLenstraClassDag.HeegnerDiscriminantsSmallCountWitness


theorem heegner_small_count_ok : CohenLenstraClassDag.Specs.HeegnerDiscriminantsSmallCountWitnessSpec := by
  intro d hd
  classical
  have hd' : d = 3 ∨ d = 7 ∨ d = 11 ∨ d = 19 := by simpa using hd
  let candidates : Finset (ℕ × ℤ × ℕ) := {(1,1,(d+1)/4),(1,-1,(d+1)/4)}
  unfold Specs.reducedPosDefFormsCount
  apply le_trans (Finset.card_le_card (t := candidates) ?_) _
  · rintro ⟨a,b,c⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    have ha := h.1.1.1
    obtain ⟨he,_,hb,hac⟩ := h.2
    have haI : (a : ℤ) ≤ c := by exact_mod_cast hac
    have ha0 : 0 ≤ (a : ℤ) := by positivity
    have hsq : b^2 ≤ (a : ℤ)^2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hb _
    have hmul := mul_le_mul_of_nonneg_left haI ha0
    have hbound : 3 * a^2 ≤ d := by
      have hI : (3 : ℤ)*(a : ℤ)^2 ≤ d := by nlinarith
      exact_mod_cast hI
    have ha2 : a ≤ 2 := by
      by_contra! hh
      have hpow : (3 : ℕ)^2 ≤ a^2 := Nat.pow_le_pow_left hh 2
      omega
    have hb2 : -2 ≤ b ∧ b ≤ 2 := by
      have hbI := abs_le.mp hb
      have h2 : (a : ℤ) ≤ 2 := by exact_mod_cast ha2
      omega
    have hbL := hb2.1
    have hbU := hb2.2
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton]
    rcases hd' with rfl|rfl|rfl|rfl <;>
      interval_cases a <;> interval_cases b <;>
      norm_num at he ⊢ <;> omega
  · simp [candidates]

end CohenLenstraClassDag.HeegnerDiscriminantsSmallCountWitness
