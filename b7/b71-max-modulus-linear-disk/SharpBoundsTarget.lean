module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b71-max-modulus-linear-disk/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum modulus bound for affine functions on the unit disk: `‖z‖ ≤ 1 → ‖a * z + b‖ ≤ C * (‖a‖ + ‖b‖)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b z : ℂ, ‖z‖ ≤ 1 → ‖a * z + b‖ ≤ C * (‖a‖ + ‖b‖)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b z hz
  rw [one_mul]
  calc
    ‖a*z+b‖ ≤ ‖a*z‖+‖b‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul]; nlinarith only [mul_le_mul_of_nonneg_left hz (norm_nonneg a)]

end SharpBounds

#print axioms SharpBounds.target_bound
