import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b72-fermat-little-p7/ (exclude .lake/) -/


namespace SharpBounds

/-- Fermat's Little Theorem on `ZMod 7`: `∀ a : ZMod 7, ((a^7 - a).val : ℝ) ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a : ZMod 7, (((a ^ 7 - a).val) : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  have h : ∀ a : ZMod 7, (a ^ 7 - a).val = 0 := by decide
  intro a
  rw [h a]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
