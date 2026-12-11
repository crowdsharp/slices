import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ab/b35-abelian-order8-groups-cyclotomic-count/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of Non-Isomorphic Abelian Groups of Order 8 (Partitions of 3: C₈, C₄×C₂, C₂³) Realized Over ℚ (`Exact count of invariant-factor types (d_1 | d_2 | d_3) with d_1*d_2*d_3 = 8 = C = 3  ((1,1,8), (1,2,4), (2,2,2))`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 8 ×ˢ (Finset.Icc 1 8 ×ˢ Finset.Icc 1 8)).filter (fun t => t.1 ∣ t.2.1 ∧ t.2.1 ∣ t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 8)).card : ℝ) = C

set_option maxRecDepth 4096

theorem target_bound : target_pred (3) := by
  have hc : ((Finset.Icc 1 8 ×ˢ (Finset.Icc 1 8 ×ˢ Finset.Icc 1 8)).filter
      (fun t => t.1 ∣ t.2.1 ∧ t.2.1 ∣ t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 8)).card = 3 := by decide
  unfold target_pred
  rw [hc]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
