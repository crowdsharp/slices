/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b190-prime-zeta-p3-n70/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Prime Zeta P(3) Partial Sum ∑_{p≤70} 1/p³ (N = 70). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 70), (1 : ℝ) / ((p : ℝ) ^ 3)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (84797648557946692562479840876249872790773676864691292662272300614878056057/485276640715985390681610126628553555519577178598900348307058690809930429000) := by
  have h : Finset.filter Nat.Prime (Finset.Icc 1 70) = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67} := by
    decide +kernel
  unfold target_pred
  rw [h]
  norm_num [Finset.sum_insert]

#print axioms target_bound

end SharpBounds
