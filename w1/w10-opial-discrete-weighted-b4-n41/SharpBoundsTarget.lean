import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-opial-discrete-weighted-b4-n41/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-opial-discrete-weighted-b4-n41` — Analysis & PDEs · Discrete Opial Inequalities):
    Weighted Discrete Lasota–Opial Finite-Difference Constant (Horizon N = 41, Stiffness Slope b = 4).
    Exact weighted discrete Lasota–Opial (1968) constant ∑_{j=0}^{40} 1/(1+4j) = 257494668050794576083596773226073085007787631/129803047157392789992684730051034607297906375 bounding ∑ |x_j+x_{j+1}||Δx_j| when x₀ = 0, attained by the harmonic-step trajectory Δx_j = 1/(1+4j). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℕ → ℝ,
    x 0 = 0 →
    (∑ j ∈ Finset.range 41, |x j + x (j + 1)| * |x (j + 1) - x j|) ≤
      C * (∑ j ∈ Finset.range 41, ((1 : ℝ) + (4 : ℝ) * (j : ℝ)) * (x (j + 1) - x j) ^ 2)

theorem target_bound : target_pred (257494668050794576083596773226073085007787631/129803047157392789992684730051034607297906375) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx0
  let d (j : ℕ) : ℝ := |x (j+1)-x j|
  let y (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, d j
  let w (j : ℕ) : ℝ := 1 + (4 : ℝ)*(j : ℝ)
  have hy0 : y 0 = 0 := by simp only [y, Finset.range_zero, Finset.sum_empty]
  have hy (k : ℕ) : y (k+1) = y k + d k := Finset.sum_range_succ d k
  have hx (k : ℕ) : |x k| ≤ y k := by
    induction k with
    | zero => rw [hx0, abs_zero, hy0]
    | succ k ih =>
      have he : x k + (x (k+1)-x k) = x (k+1) := by ring
      change |x (k+1)| ≤ y (k+1)
      rw [hy]
      calc
        _ = |x k + (x (k+1)-x k)| := congrArg abs he.symm
        _ ≤ |x k| + d k := abs_add_le _ _
        _ ≤ _ := add_le_add ih le_rfl
  have hterm : (∑ j ∈ Finset.range 41, |x j+x (j+1)| * d j) ≤ (y 41)^2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range 41, (y j+y (j+1))*d j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (add_le_add (hx j) (hx (j+1)))) (abs_nonneg _)
      _ = ∑ j ∈ Finset.range 41, ((y (j+1))^2-(y j)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hy]
        ring
      _ = _ := by rw [Finset.sum_range_sub (fun k => (y k)^2), hy0]; norm_num
  have hw (j : ℕ) : 0 < w j := by dsimp only [w]; positivity
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range 41)
    (r := d) (f := fun j => 1/w j) (g := fun j => w j*(x (j+1)-x j)^2)
    (fun j _ => div_nonneg zero_le_one (hw j).le)
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    (fun j _ => by
      dsimp only [d]
      rw [sq_abs, ← mul_assoc, div_mul_cancel₀ _ (hw j).ne', one_mul])
  have hW : (∑ j ∈ Finset.range 41, (1 : ℝ)/w j) = (257494668050794576083596773226073085007787631/129803047157392789992684730051034607297906375 : ℝ) := by
    norm_num [w, Finset.sum_range_succ]
  rw [hW] at hc
  exact hterm.trans hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
