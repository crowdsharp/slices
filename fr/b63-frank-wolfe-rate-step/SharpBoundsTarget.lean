/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b63-frank-wolfe-rate-step/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Frank–Wolfe inductive step inequality: `((k : ℝ)/(k+2)) * (2/(k+1)) + 2/(k+2)^2 ≤ (2 / (k + 2)) / C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    C * (((k : ℝ) / ((k : ℝ) + 2)) * (2 / ((k : ℝ) + 1)) + 2 / (((k : ℝ) + 2) ^ 2)) ≤ 2 / ((k : ℝ) + 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro k hk
  have hp1 : 0 < (k : ℝ) + 1 := by positivity
  have hp2 : 0 < (k : ℝ) + 2 := by positivity
  have heq : 2 / ((k : ℝ) + 2) -
      ((k : ℝ) / ((k : ℝ) + 2) * (2 / ((k : ℝ) + 1)) + 2 / ((k : ℝ) + 2)^2) =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)^2) := by
    field_simp [hp1.ne', hp2.ne']
    ring
  rw [one_mul, ← sub_nonneg, heq]
  positivity

#print axioms target_bound

end SharpBounds
