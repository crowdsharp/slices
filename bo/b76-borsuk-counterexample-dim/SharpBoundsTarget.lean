import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/b76-borsuk-counterexample-dim/ (exclude .lake/) -/


namespace SharpBounds

/-- Bondarenko–Jenrich–Brouwer Borsuk counterexample dimension `2^6 = 64 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℕ := 6
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (((2 ^ k : ℕ) : ℝ) ≤ C)

theorem target_bound : target_pred (64) := by
  exact ⟨by simp,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
