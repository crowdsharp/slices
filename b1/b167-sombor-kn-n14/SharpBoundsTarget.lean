/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/so/b167-sombor-kn-n14/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Sombor Index of Complete Graph SO(K_14) (complete K_14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (Real.sqrt 2 / 2) * ((14 * (14 - 1) ^ 2 : ℕ) : ℝ)

theorem target_bound : target_pred (1673014644287259 / 1000000000000) := by
  unfold target_pred
  have hs : (1414213562373 / 1000000000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
  linarith only [hs]

#print axioms target_bound

end SharpBounds
