import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-bhatia-davis-variance-cap-13-mean-12/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-bhatia-davis-variance-cap-13-mean-12` — Probability · Moment & Concentration Inequalities):
    Bhatia–Davis Mean-Constrained Variance Upper Bound on [0, 13] at Expectation μ = 12.
    R. Bhatia and C. Davis's (2000) exact mean-pinned variance ceiling (M − μ)(μ − 0) = 12 on [0, 13] at mean μ = 12, strictly improving Popoviciu's (1935) bound M²/4 = 169/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (13 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (12 : ℝ) →
    (∑ i : Fin n, w i * (x i - (12 : ℝ)) ^ 2) ≤ C

theorem target_bound : target_pred (12) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hw hmass hmean
  have hpoint : ∀ i : Fin n, w i * (x i - 12) ^ 2 ≤
      w i * ((-11 : ℝ) * x i + 144) := by
    intro i
    obtain ⟨hwi, hxi, hxiM⟩ := hw i
    apply mul_le_mul_of_nonneg_left _ hwi
    nlinarith only [mul_nonneg hxi (sub_nonneg.mpr hxiM)]
  refine (Finset.sum_le_sum (fun i _ => hpoint i)).trans ?_
  have hlinear (i : Fin n) : w i * ((-11 : ℝ) * x i + 144) =
      (-11 : ℝ) * (w i * x i) + (144 : ℝ) * w i := by ring
  simp only [hlinear, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
