import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b72-hensel-sq-mod25/ (exclude .lake/) -/


namespace SharpBounds

/-- 5-adic Hensel lift of `√(-1)` mod `25`: `∃ x : ZMod 25, x.val % 5 = 2 ∧ ((x^2 + 1).val : ℝ) ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x : ZMod 25, x.val % 5 = 2 ∧ (((x ^ 2 + 1).val) : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  refine ⟨7, by decide, ?_⟩
  have h : ((7 : ZMod 25)^2 + 1).val = 0 := by decide
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
