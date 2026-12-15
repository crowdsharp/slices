import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b397-moment-tail-k3-k29/ (exclude .lake/) -/


namespace SharpBounds

/-- Third-Moment Concentration Tail 1/(1 + k³) at k = 29 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((1 : ℝ) / (1 + ((29 : ℝ) ^ 3))) ≤ C

theorem target_bound : target_pred (1/24390) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
