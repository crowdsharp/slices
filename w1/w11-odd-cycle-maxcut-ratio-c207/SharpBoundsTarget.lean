import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SharpBounds

private theorem alternating_sign (j : ℕ) : (-1 : ℝ)^j = 1 ∨ (-1 : ℝ)^j = -1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h]; norm_num
    · left; rw [pow_succ, h]; norm_num

/- @donor: odd-cycle-parity-maxcut-chubbychacha | A sign labeling on an odd closed cycle must have a non-cut edge. -/
theorem odd_cycle_cut_bound (k : ℕ) (s : ℕ → ℝ) (hclose : s (2*k+1) = s 0)
    (hs : ∀ j ∈ Finset.range (2*k+1), s j = 1 ∨ s j = -1) :
    (∑ j ∈ Finset.range (2*k+1), (s (j+1)-s j)^2/4) ≤ ((2*k : ℕ) : ℝ) := by
  have hav (j : ℕ) (hj : j ≤ 2*k+1) : s j = 1 ∨ s j = -1 := by
    rcases lt_or_eq_of_le hj with h | h
    · exact hs j (Finset.mem_range.mpr h)
    · rw [h, hclose]
      exact hs 0 (Finset.mem_range.mpr (by omega))
  have hex : ∃ j ∈ Finset.range (2*k+1), s (j+1) = s j := by
    by_contra hn
    have hneg (j : ℕ) (hj : j < 2*k+1) : s (j+1) = -s j := by
      have hd : s (j+1) ≠ s j := fun h => hn ⟨j,Finset.mem_range.mpr hj,h⟩
      rcases hav j (by omega) with h₁ | h₁ <;>
        rcases hav (j+1) (by omega) with h₂ | h₂
      · exact (hd (h₂.trans h₁.symm)).elim
      · rw [h₁,h₂]
      · rw [h₁,h₂]; norm_num
      · exact (hd (h₂.trans h₁.symm)).elim
    have hp (j : ℕ) (hj : j ≤ 2*k+1) : s j = (-1 : ℝ)^j * s 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [hneg j (by omega), ih (by omega), pow_succ]
        ring
    have h := hp (2*k+1) le_rfl
    rw [hclose, pow_succ, pow_mul] at h
    norm_num at h
    rcases hav 0 (by omega) with he | he <;> linarith only [h,he]
  obtain ⟨e,he,hflat⟩ := hex
  have hi (i : ℕ) (hmem : i ∈ (Finset.range (2*k+1)).erase e) :
      (s (i+1)-s i)^2/4 ≤ (1 : ℝ) := by
    have hil := Finset.mem_range.mp (Finset.mem_of_mem_erase hmem)
    rcases hav i (by omega) with h₁ | h₁ <;>
      rcases hav (i+1) (by omega) with h₂ | h₂ <;> norm_num [h₁,h₂]
  have hsum := Finset.sum_le_sum (s := (Finset.range (2*k+1)).erase e) (fun i hi' => hi i hi')
  have hcard : ((Finset.range (2*k+1)).erase e).card = 2*k := by
    simp only [Finset.card_erase_of_mem he, Finset.card_range]
    omega
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hsum
  rw [← Finset.sum_erase_add _ _ he, hflat, sub_self]
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using hsum

example (s : ℕ → ℝ) (h : s 3 = s 0)
    (hs : ∀ j ∈ Finset.range 3, s j = 1 ∨ s j = -1) :
    (∑ j ∈ Finset.range 3, (s (j+1)-s j)^2/4) ≤ (2 : ℝ) := by
  simpa using odd_cycle_cut_bound 1 s h hs
/- @end_donor -/

private theorem odd_cycle_cut_attains (k : ℕ) :
    ∃ s : ℕ → ℝ, s (2*k+1) = s 0 ∧
      (∀ j ∈ Finset.range (2*k+1), s j = 1 ∨ s j = -1) ∧
      (∑ j ∈ Finset.range (2*k+1), (s (j+1)-s j)^2/4) = ((2*k : ℕ) : ℝ) := by
  let s (j : ℕ) : ℝ := if j < 2*k+1 then (-1)^j else 1
  have hs (j : ℕ) (hj : j < 2*k+1) : s j = (-1 : ℝ)^j := by simp [s,hj]
  have hlast : s (2*k+1) = 1 := by simp [s]
  have hprev : s (2*k) = 1 := by rw [hs _ (by omega), pow_mul]; norm_num
  have hzero : s 0 = 1 := by rw [hs _ (by omega)]; norm_num
  refine ⟨s, hlast.trans hzero.symm, ?_, ?_⟩
  · intro j hj
    rw [hs _ (Finset.mem_range.mp hj)]
    exact alternating_sign j
  · rw [Finset.sum_range_succ,hlast,hprev]
    have hterm (j : ℕ) (hj : j ∈ Finset.range (2*k)) :
        (s (j+1)-s j)^2/4 = 1 := by
      have hl := Finset.mem_range.mp hj
      rw [hs j (by omega), hs (j+1) (by omega), pow_succ (-1 : ℝ) j]
      rcases alternating_sign j with he | he <;> rw [he] <;> norm_num
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-odd-cycle-maxcut-ratio-c207` — Combinatorial Optimization · Max-Cut Odd-Cycle Frustration):
    Odd-Cycle C_207 Exact Maximum Cut Edge Fraction (206/207).
    Exact maximum cut edge density 206/207 of the 207-cycle C_207, strictly below the LP relaxation bound 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ s : ℕ → ℝ,
    s 207 = s 0 →
    (∀ j ∈ Finset.range 207, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 207, ((s (j + 1) - s j) ^ 2) / 4) ≤ C * (207 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (206/207 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro s hc hs
  have h := odd_cycle_cut_bound 103 s hc hs
  norm_num at h ⊢
  exact h

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (206/207 : ℝ) ≤ C := by
  obtain ⟨s,hclosed,hs,hcount⟩ := odd_cycle_cut_attains 103
  have hw := h.2 s hclosed hs
  rw [hcount] at hw
  norm_num at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
