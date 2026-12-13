import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b173-catalan-ratio-n1/ (exclude .lake/) -/


namespace SharpBounds

/-- Normalized Catalan Decay C_1/4^1 (n = 1). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.choose (2 * 1) 1 / (1 + 1) : ℕ) : ℝ) / ((4 ^ 1 : ℕ) : ℝ)

theorem target_bound : target_pred (1/4) := by
  unfold target_pred
  rw [Nat.choose_eq_factorial_div_factorial (show 1 ≤ 2 * 1 by decide)]
  norm_num [Nat.factorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
