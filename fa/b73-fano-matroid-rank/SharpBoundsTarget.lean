import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b73-fano-matroid-rank/ (exclude .lake/) -/


namespace SharpBounds

/-- Fano matroid `F₇` basis count `choose 7 3 - 7 = 28` and rank `3` (`C = 3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℕ := 3
  Nat.choose 7 r - 7 = 28 ∧ C ≤ (r : ℝ)

theorem target_bound : target_pred (3) := by
  norm_num [target_pred, Nat.choose]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
