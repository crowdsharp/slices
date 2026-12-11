/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lll-gram-schmidt-dim7-delta-13-15/ (exclude .lake/) -/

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

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lll-gram-schmidt-dim7-delta-13-15` — Lattice Reduction & Cryptography · LLL Bounds):
    LLL Rank-7 Gram–Schmidt Squared-Norm Ratio Constant at δ = 13/15.
    Exact rank-7 Lovász LLL squared Gram–Schmidt ratio (4/(4δ−1))^6 = 46656000000/2565726409 at δ = 13/15 (attained when |μ_j| = 1/2 across all 6 adjacent pairs). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (g mu : ℕ → ℝ),
    (∀ j : ℕ, 0 < g j ∧ |mu j| ≤ (1 : ℝ) / 2 ∧ ((13 : ℝ) / (15 : ℝ)) * g j ≤ g (j + 1) + (mu j) ^ 2 * g j) →
    g 0 ≤ C * g 6

theorem target_bound : target_pred (46656000000/2565726409) := by
  refine ⟨by norm_num, fun g mu h => ?_⟩
  simpa only [show ((1:ℝ)/(13/15-1/4))^6 = 46656000000/2565726409 by norm_num] using
    gram_schmidt_decay (13/15) (by norm_num) 6 g mu h

end SharpBounds

#print axioms SharpBounds.target_bound
