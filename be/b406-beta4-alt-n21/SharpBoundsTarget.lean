import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b406-beta4-alt-n21/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(4) Partial Sums (n = 21) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 21, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 4))

theorem target_bound : target_pred (2171830546314300022149333992928017995940238168649125920391516641/2196109166678552207758815326582433205315343858291079873687890625) := by
  norm_num [target_pred, Finset.sum_range_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
