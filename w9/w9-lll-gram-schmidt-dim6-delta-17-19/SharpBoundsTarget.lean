/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lll-gram-schmidt-dim6-delta-17-19/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- @donor: lll-lovasz-all-step-decay | Iterate the sharp one-step Lovász Gram–Schmidt norm ratio. -/
private theorem gram_schmidt_decay (δ : ℝ) (hδ : 1/4 < δ) (d : ℕ) (g mu : ℕ → ℝ)
    (h : ∀ j, 0 < g j ∧ |mu j| ≤ 1/2 ∧ δ*g j ≤ g (j+1)+(mu j)^2*g j) :
    g 0 ≤ (1/(δ-1/4))^d * g d := by
  have hc : 0 < δ-1/4 := sub_pos.mpr hδ
  have hr : 0 ≤ 1/(δ-1/4) := div_nonneg zero_le_one hc.le
  have hstep (j : ℕ) : g j ≤ (1/(δ-1/4))*g (j+1) := by
    obtain ⟨hg,hm,hL⟩ := h j
    have hsq := pow_le_pow_left₀ (abs_nonneg (mu j)) hm 2
    rw [sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq hg.le
    have hδg : (δ-1/4)*g j ≤ g (j+1) := by nlinarith only [hL,hmul]
    have hdiv : g j ≤ g (j+1)/(δ-1/4) :=
      (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hδg)
    rw [div_eq_mul_inv, mul_comm] at hdiv
    simpa only [one_div] using hdiv
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (1/(δ-1/4))^d*g d := ih
      _ ≤ (1/(δ-1/4))^d*((1/(δ-1/4))*g (d+1)) :=
        mul_le_mul_of_nonneg_left (hstep d) (pow_nonneg hr d)
      _ = _ := by rw [pow_succ, mul_assoc]

example (d : ℕ) (g mu : ℕ → ℝ)
    (h : ∀ j : ℕ, 0 < g j ∧ |mu j| ≤ (1 : ℝ)/2 ∧ ((3 : ℝ)/4)*g j ≤
      g (j+1)+(mu j)^2*g j) :
    g 0 ≤ (2:ℝ)^d*g d := by
  simpa only [show (1 : ℝ) / (3/4-1/4) = 2 by norm_num] using
    gram_schmidt_decay (3/4) (by norm_num) d g mu h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lll-gram-schmidt-dim6-delta-17-19` — Lattice Reduction & Cryptography · LLL Bounds):
    LLL Rank-6 Gram–Schmidt Squared-Norm Ratio Constant at δ = 17/19.
    Exact rank-6 Lovász LLL squared Gram–Schmidt ratio (4/(4δ−1))^5 = 2535525376/282475249 at δ = 17/19 (attained when |μ_j| = 1/2 across all 5 adjacent pairs). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (g mu : ℕ → ℝ),
    (∀ j : ℕ, 0 < g j ∧ |mu j| ≤ (1 : ℝ) / 2 ∧ ((17 : ℝ) / (19 : ℝ)) * g j ≤ g (j + 1) + (mu j) ^ 2 * g j) →
    g 0 ≤ C * g 5

theorem target_bound : target_pred (2535525376/282475249) := by
  refine ⟨by norm_num, fun g mu h => ?_⟩
  simpa only [show ((1:ℝ)/(17/19-1/4))^5 = 2535525376/282475249 by norm_num] using
    gram_schmidt_decay (17/19) (by norm_num) 5 g mu h

end SharpBounds

#print axioms SharpBounds.target_bound
