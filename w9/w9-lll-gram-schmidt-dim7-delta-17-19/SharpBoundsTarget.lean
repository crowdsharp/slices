/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lll-gram-schmidt-dim7-delta-17-19/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lll-gram-schmidt-dim7-delta-17-19` — Lattice Reduction & Cryptography · LLL Bounds):
    LLL Rank-7 Gram–Schmidt Squared-Norm Ratio Constant at δ = 17/19.
    Exact rank-7 Lovász LLL squared Gram–Schmidt ratio (4/(4δ−1))^6 = 192699928576/13841287201 at δ = 17/19 (attained when |μ_j| = 1/2 across all 6 adjacent pairs). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (g mu : ℕ → ℝ),
    (∀ j : ℕ, 0 < g j ∧ |mu j| ≤ (1 : ℝ) / 2 ∧ ((17 : ℝ) / (19 : ℝ)) * g j ≤ g (j + 1) + (mu j) ^ 2 * g j) →
    g 0 ≤ C * g 6

private theorem lovasz_norm_decay (δ : ℝ) (hδ : (1 / 4 : ℝ) < δ)
    (g μ : ℕ → ℝ)
    (h : ∀ j : ℕ, 0 < g j ∧ |μ j| ≤ (1 : ℝ) / 2 ∧
      δ * g j ≤ g (j + 1) + (μ j) ^ 2 * g j) (d : ℕ) :
    g 0 ≤ ((δ - 1 / 4)⁻¹) ^ d * g d := by
  have hk : 0 < δ - 1 / 4 := sub_pos.mpr hδ
  have hstep (j : ℕ) : g j ≤ (δ - 1 / 4)⁻¹ * g (j + 1) := by
    obtain ⟨hg, hμ, hL⟩ := h j
    have hs := (sq_le_sq₀ (abs_nonneg (μ j)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hμ
    rw [sq_abs] at hs
    have hsg := mul_le_mul_of_nonneg_right hs hg.le
    have hb : g j * (δ - 1 / 4) ≤ g (j + 1) := by nlinarith only [hsg, hL]
    simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hk).2 hb
  induction d with
  | zero => simp
  | succ n ih =>
    calc
      g 0 ≤ ((δ - 1 / 4)⁻¹) ^ n * g n := ih
      _ ≤ ((δ - 1 / 4)⁻¹) ^ n * ((δ - 1 / 4)⁻¹ * g (n + 1)) :=
        mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg (inv_nonneg.mpr hk.le) n)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem target_bound : target_pred (192699928576 / 13841287201) := by
  refine ⟨by norm_num, ?_⟩
  intro g μ h
  have hb := lovasz_norm_decay (17 / 19 : ℝ) (by norm_num) g μ h 6
  rwa [show (((17 / 19 : ℝ) - 1 / 4)⁻¹) ^ 6 = 192699928576 / 13841287201 by norm_num] at hb

#print axioms target_bound

end SharpBounds
