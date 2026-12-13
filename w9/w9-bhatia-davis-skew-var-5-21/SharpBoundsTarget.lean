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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-bhatia-davis-skew-var-5-21/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-bhatia-davis-skew-var-5-21` — Probability & Concentration · Bhatia–Davis Variance):
    Bhatia–Davis Exact Mean-Zero Variance Proxy on Asymmetric Interval [−5, 21].
    Bhatia–Davis (2000) exact second-moment bound for mean-zero random variables supported in [−5, 21]: sharp constant a·b = 105 vs. symmetric L∞ envelope b² = 441. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(5 : ℝ)) ≤ x i ∧ x i ≤ (21 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ C

theorem target_bound : target_pred (105) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hw hmass hmean
  have hpoint : ∀ i : Fin n, w i * (x i) ^ 2 ≤
      w i * ((16 : ℝ) * x i + (105 : ℝ)) := by
    intro i
    obtain ⟨hwi, hxi, hxiM⟩ := hw i
    apply mul_le_mul_of_nonneg_left _ hwi
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxi) (sub_nonneg.mpr hxiM)]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hpoint i)
  have hlinear (i : Fin n) : w i * ((16 : ℝ) * x i + (105 : ℝ)) =
      (16 : ℝ) * (w i * x i) + (105 : ℝ) * w i := by ring
  simp only [hlinear, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_one] at hs
  rw [hmean] at hs
  norm_num at hs
  exact hs

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
