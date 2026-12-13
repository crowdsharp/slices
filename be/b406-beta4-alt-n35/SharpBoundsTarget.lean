import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b406-beta4-alt-n35/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(4) Partial Sums (n = 35) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 35, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 4))

theorem target_bound : target_pred (2320669882172751146708159843582698823685660743518654946186764320174018769143893185205778583379103879381897521/2346612688566839942786685870524306510578783426015324304766517924725050295654494073158777548687841756844140625) := by
  norm_num [target_pred, Finset.sum_range_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
