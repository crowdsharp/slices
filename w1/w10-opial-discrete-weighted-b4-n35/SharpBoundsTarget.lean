import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace SharpBounds

private theorem opial_telescoping (n : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, (u j + u (j+1)) * (u (j+1) - u j)) = u n^2 - u 0^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring1

/- @donor: weighted-discrete-opial-chubbychacha | Exact reciprocal-weight bound for the absolute discrete Opial sum. -/
theorem discrete_opial_weighted (n : ℕ) (w x : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hx : x 0 = 0) :
    (∑ j ∈ Finset.range n, |x j + x (j+1)| * |x (j+1)-x j|) ≤
      (∑ j ∈ Finset.range n, (w j)⁻¹) *
        (∑ j ∈ Finset.range n, w j * (x (j+1)-x j)^2) := by
  let z (j : ℕ) : ℝ := |x (j+1)-x j|
  let s (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, z i
  have hs (j : ℕ) : s (j+1) = s j + z j := Finset.sum_range_succ ..
  have hxle (j : ℕ) : |x j| ≤ s j := by
    induction j with
    | zero => simp [s,hx]
    | succ j ih =>
      calc
        |x (j+1)| = |x j + (x (j+1)-x j)| := by rw [← add_sub_assoc, add_sub_cancel_left]
        _ ≤ |x j| + z j := abs_add_le _ _
        _ ≤ s (j+1) := by rw [hs]; exact add_le_add ih le_rfl
  have htel : (∑ j ∈ Finset.range n, (s j + s (j+1)) * z j) = (s n)^2 := by
    have hd (j : ℕ) : s (j+1)-s j = z j := by rw [hs, add_sub_cancel_left]
    simpa only [hd, show s 0 = 0 by simp [s], zero_pow (by decide : 2 ≠ 0), sub_zero]
      using opial_telescoping n s
  calc
    _ ≤ ∑ j ∈ Finset.range n, (s j+s (j+1))*z j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add (hxle j) (hxle (j+1)))) (abs_nonneg _)
    _ = (s n)^2 := htel
    _ ≤ _ := by
      dsimp only [s]
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _
        exact inv_nonneg.mpr (hw j).le
      · intro j _
        exact mul_nonneg (hw j).le (sq_nonneg _)
      · intro j _
        rw [← mul_assoc, inv_mul_cancel₀ (hw j).ne', one_mul]
        exact (sq_abs _).le

example (x : ℕ → ℝ) (h : x 0 = 0) :
    |x 0 + x 1| * |x 1 - x 0| ≤ (x 1 - x 0)^2 := by
  simpa [Finset.sum_range_one] using
    discrete_opial_weighted 1 (fun _ => 1) x (by norm_num) h
/- @end_donor -/

private theorem discrete_opial_sharp (n : ℕ) (w : ℕ → ℝ) (hn : 0 < n)
    (hw : ∀ j, 0 < w j) (C : ℝ)
    (h : ∀ x : ℕ → ℝ, x 0 = 0 →
      (∑ j ∈ Finset.range n, |x j + x (j+1)| * |x (j+1)-x j|) ≤
      C * (∑ j ∈ Finset.range n, w j * (x (j+1)-x j)^2)) :
    (∑ j ∈ Finset.range n, (w j)⁻¹) ≤ C := by
  let x (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, (w i)⁻¹
  have hx0 : x 0 = 0 := by simp [x]
  have hxpos (j : ℕ) : 0 ≤ x j := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hw i).le
  have hstep (j : ℕ) : x (j+1)-x j = (w j)⁻¹ := by
    simp only [x, Finset.sum_range_succ, add_sub_cancel_left]
  have hsteppos (j : ℕ) : 0 ≤ x (j+1)-x j := by rw [hstep]; exact inv_nonneg.mpr (hw j).le
  have hnum :
      (∑ j ∈ Finset.range n, |x j+x (j+1)| * |x (j+1)-x j|) = (x n)^2 := by
    simpa only [abs_of_nonneg (add_nonneg (hxpos _) (hxpos _)), abs_of_nonneg (hsteppos _),
      hx0, zero_pow (by decide : 2 ≠ 0), sub_zero] using opial_telescoping n x
  have hden : (∑ j ∈ Finset.range n, w j * (x (j+1)-x j)^2) = x n := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hstep, pow_two, ← mul_assoc, mul_inv_cancel₀ (hw j).ne', one_mul]
  have hmass : 0 < x n :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) ⟨0, Finset.mem_range.mpr hn⟩
  have hz := h x hx0
  rw [hnum,hden,pow_two] at hz
  exact le_of_mul_le_mul_right hz hmass

end SharpBounds


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-opial-discrete-weighted-b4-n35` — Analysis & PDEs · Discrete Opial Inequalities):
    Weighted Discrete Lasota–Opial Finite-Difference Constant (Horizon N = 35, Stiffness Slope b = 4).
    Exact weighted discrete Lasota–Opial (1968) constant ∑_{j=0}^{34} 1/(1+4j) = 229497946929177322874448605411099422111/118059546052049385561497056358043647625 bounding ∑ |x_j+x_{j+1}||Δx_j| when x₀ = 0, attained by the harmonic-step trajectory Δx_j = 1/(1+4j). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℕ → ℝ,
    x 0 = 0 →
    (∑ j ∈ Finset.range 35, |x j + x (j + 1)| * |x (j + 1) - x j|) ≤
      C * (∑ j ∈ Finset.range 35, ((1 : ℝ) + (4 : ℝ) * (j : ℝ)) * (x (j + 1) - x j) ^ 2)

end SharpBounds

namespace SharpBounds
private theorem exact_reciprocal_total :
    (∑ j ∈ Finset.range 35, ((1 : ℝ) + 4 * (j : ℝ))⁻¹) = (229497946929177322874448605411099422111/118059546052049385561497056358043647625 : ℝ) := by
  norm_num [Finset.sum_range_succ]

theorem target_bound : target_pred (229497946929177322874448605411099422111/118059546052049385561497056358043647625 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  have h := discrete_opial_weighted 35 (fun j => 1 + (4 : ℝ) * (j : ℝ)) x
    (by intro j; positivity) hx
  rw [exact_reciprocal_total] at h
  exact h

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (229497946929177322874448605411099422111/118059546052049385561497056358043647625 : ℝ) ≤ C := by
  have h := discrete_opial_sharp 35 (fun j => 1 + (4 : ℝ) * (j : ℝ))
    (by norm_num) (by intro j; positivity) C hc.2
  rw [exact_reciprocal_total] at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
