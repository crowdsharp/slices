/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w9-lll-gram-schmidt-all-step-decay-11-13`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w9-lll-gram-schmidt-all-step-decay-11-13/ (exclude .lake/) -/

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

/-- Classical ∀n Capstone Summit (`summit-w9-lll-gram-schmidt-all-step-decay-11-13`, `S-1849`):
    Lovász LLL All-Dimension Gram–Schmidt Squared-Norm Decay Theorem at Reduction Parameter δ = 11/13.
    Proves by induction over arbitrary lattice rank d ∈ ℕ that any size-reduced (|μ_j| ≤ 1/2) and δ-Lovász-reduced (δ = 11/13) Gram–Schmidt sequence satisfies g₀ ≤ (52/31)^d g_d.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w9-lll-gram-schmidt-all-step-decay-11-13/`. -/
def target_conjecture : Prop :=
  ∀ (d : ℕ) (g mu : ℕ → ℝ),
    (∀ j : ℕ, 0 < g j ∧ |mu j| ≤ (1 : ℝ) / 2 ∧ ((11 : ℝ) / (13 : ℝ)) * g j ≤ g (j + 1) + (mu j) ^ 2 * g j) →
    g 0 ≤ (((52 : ℝ) / (31 : ℝ)) ^ d) * g d

theorem target_theorem : target_conjecture := by
  intro d g mu h
  simpa only [show (1:ℝ)/(11/13-1/4) = 52/31 by norm_num] using
    gram_schmidt_decay (11/13) (by norm_num) d g mu h

end SharpBounds

#print axioms SharpBounds.target_theorem
