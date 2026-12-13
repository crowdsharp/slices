import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-diaz-metcalf-slopes-11-16/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-diaz-metcalf-slopes-11-16` — Analysis & Inequalities · Diaz–Metcalf Bounds):
    Diaz–Metcalf Complementary Slope Constant on Cone 11 u_i ≤ v_i ≤ 16 u_i.
    Exact Diaz–Metcalf (1963) additive reverse inner-product constant m + M = 27 for 11 u_i ≤ v_i ≤ 16 u_i, strictly below the symmetric upper-slope bound 2M = 32. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ (11 : ℝ) * u i ≤ v i ∧ v i ≤ (16 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (176 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ C * (∑ i : Fin n, u i * v i)

theorem target_bound : target_pred (27) := by
  refine ⟨by norm_num, ?_⟩
  intro n u v h
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨_, hlo, hhi⟩ := h i
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
