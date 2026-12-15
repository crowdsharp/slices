import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b73-fano-matroid-bases/ (exclude .lake/) -/


namespace SharpBounds

/-- Fano matroid `F₇` basis count `choose 7 3 - 7 ≥ C` (`C = 28`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 7
  C ≤ (Nat.choose n 3 : ℝ) - (n : ℝ)

theorem target_bound : target_pred (28) := by
  norm_num [target_pred, Nat.choose]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
