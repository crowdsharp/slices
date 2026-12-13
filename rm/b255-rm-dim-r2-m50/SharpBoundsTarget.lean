import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under rm/b255-rm-dim-r2-m50/ (exclude .lake/) -/


namespace SharpBounds

/-- Reed–Muller Dimension dim RM(2, 50) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ i ∈ Finset.range (2 + 1), ((Nat.choose 50 i) : ℝ))

theorem target_bound : target_pred (1276) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
