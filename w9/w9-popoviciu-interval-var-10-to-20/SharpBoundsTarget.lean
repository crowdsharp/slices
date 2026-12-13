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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-popoviciu-interval-var-10-to-20/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-popoviciu-interval-var-10-to-20` — Probability & Concentration · Popoviciu Variance):
    Popoviciu Exact Variance Upper Constant on Interval [10, 20] (Width Δ = 10).
    Popoviciu's (1935) exact unconstrained-mean variance ceiling (b−a)²/4 = 25 for distributions on [10, 20], improving the uncentered diameter square Δ² = 100 by 4×. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (10 : ℝ) ≤ x i ∧ x i ≤ (20 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) - (∑ i : Fin n, w i * x i) ^ 2 ≤ C

theorem target_bound : target_pred (25) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hw hmass
  have hpoint : ∀ i : Fin n, w i * (x i) ^ 2 ≤
      w i * ((30 : ℝ) * x i + (-200 : ℝ)) := by
    intro i
    obtain ⟨hwi, hxi, hxiM⟩ := hw i
    apply mul_le_mul_of_nonneg_left _ hwi
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxi) (sub_nonneg.mpr hxiM)]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hpoint i)
  have hlinear (i : Fin n) : w i * ((30 : ℝ) * x i + (-200 : ℝ)) =
      (30 : ℝ) * (w i * x i) + (-200 : ℝ) * w i := by ring
  simp only [hlinear, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_one] at hs
  nlinarith only [hs, sq_nonneg ((∑ i : Fin n, w i * x i) - (15 : ℝ))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
