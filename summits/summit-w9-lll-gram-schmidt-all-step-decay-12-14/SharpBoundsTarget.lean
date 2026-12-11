/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w9-lll-gram-schmidt-all-step-decay-12-14`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w9-lll-gram-schmidt-all-step-decay-12-14/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w9-lll-gram-schmidt-all-step-decay-12-14`, `S-1850`):
    Lovász LLL All-Dimension Gram–Schmidt Squared-Norm Decay Theorem at Reduction Parameter δ = 6/7.
    Proves by induction over arbitrary lattice rank d ∈ ℕ that any size-reduced (|μ_j| ≤ 1/2) and δ-Lovász-reduced (δ = 6/7) Gram–Schmidt sequence satisfies g₀ ≤ (28/17)^d g_d.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w9-lll-gram-schmidt-all-step-decay-12-14/`. -/
def target_conjecture : Prop :=
  ∀ (d : ℕ) (g mu : ℕ → ℝ),
    (∀ j : ℕ, 0 < g j ∧ |mu j| ≤ (1 : ℝ) / 2 ∧ ((6 : ℝ) / (7 : ℝ)) * g j ≤ g (j + 1) + (mu j) ^ 2 * g j) →
    g 0 ≤ (((28 : ℝ) / (17 : ℝ)) ^ d) * g d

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

theorem target_theorem : target_conjecture := by
  intro d g μ h
  have hb := lovasz_norm_decay (6 / 7 : ℝ) (by norm_num) g μ h d
  rwa [show ((6 / 7 : ℝ) - 1 / 4)⁻¹ = 28 / 17 by norm_num] at hb

#print axioms target_theorem

end SharpBounds
