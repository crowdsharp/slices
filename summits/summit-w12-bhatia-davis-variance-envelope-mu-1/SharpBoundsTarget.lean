/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-bhatia-davis-variance-envelope-mu-1`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-bhatia-davis-variance-envelope-mu-1/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-bhatia-davis-variance-envelope-mu-1`, `S-2191`):
    Bhatia–Davis All-n Mean-Constrained Variance Upper Bound on [0, 3] at Mean μ = 1.
    Proves Bhatia & Davis's (2000) sharp variance upper bound Var(X) ≤ (M − μ)(μ − m) = 2 across all finite probability distributions on [0, 3] with mean 1.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-bhatia-davis-variance-envelope-mu-1/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (3 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (1 : ℝ) →
    (∑ i : Fin n, w i * (x i - (1 : ℝ)) ^ 2) ≤ (2 : ℝ)

private theorem variance_cap {n : ℕ} (w x : Fin n → ℝ) (M μ : ℝ)
    (h : ∀ i, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ M)
    (hw : (∑ i, w i) = 1) (hμ : (∑ i, w i * x i) = μ) :
    (∑ i, w i * (x i - μ) ^ 2) ≤ (M - μ) * μ := by
  calc
    _ ≤ ∑ i, w i * ((M - 2 * μ) * x i + μ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (h i).1
      nlinarith only [mul_nonneg (h i).2.1 (sub_nonneg.mpr (h i).2.2)]
    _ = ∑ i, ((M - 2 * μ) * (w i * x i) + μ ^ 2 * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hμ]
      ring

theorem target_theorem : target_conjecture := by
  intro n w x h hw hm
  have hb := variance_cap w x 3 1 h hw hm
  norm_num at hb
  exact hb

#print axioms target_theorem

end SharpBounds
