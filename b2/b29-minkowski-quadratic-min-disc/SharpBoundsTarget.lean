/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b29-minkowski-quadratic-min-disc/ (exclude .lake/) -/

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Sharp quadratic discriminant lower bound `|d_K| ≥ C` for every degree-2 number field `K` (`C = 3` exact). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → C ≤ (Int.natAbs (NumberField.discr K) : ℝ)

theorem target_bound : target_pred 3 := by
  refine ⟨by norm_num,?_⟩
  intro K _ _ hK
  have h := NumberField.abs_discr_gt_two (K := K) (by omega)
  rw [← Int.natCast_natAbs] at h
  have h₁ : 3 ≤ (NumberField.discr K).natAbs := by omega
  exact_mod_cast h₁

#print axioms target_bound

end SharpBounds
