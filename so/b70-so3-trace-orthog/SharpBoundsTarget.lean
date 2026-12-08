module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/so/b70-so3-trace-orthog/ (exclude .lake/) -/


namespace SharpBounds

/-- `SO(3)` rotation trace ceiling `|1 + 2 * Real.cos θ| ≤ C` (`C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ θ : ℝ, |1 + 2 * Real.cos θ| ≤ C

theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, ?_⟩
  intro θ
  exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩

end SharpBounds

#print axioms SharpBounds.target_bound
