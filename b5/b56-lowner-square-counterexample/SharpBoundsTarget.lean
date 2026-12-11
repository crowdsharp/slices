module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b56-lowner-square-counterexample/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Löwner Antitonicity of Inversion on `2×2` Diagonal Positive Definite Matrices:
    `0 < A ≤ B ⇒ B⁻¹ ≤ C · A⁻¹` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a1 a2 b1 b2 : ℝ, 0 < a1 → 0 < a2 → a1 ≤ b1 → a2 ≤ b2 →
    1 / b1 ≤ C * (1 / a1) ∧ 1 / b2 ≤ C * (1 / a2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ h₁ h₂
  simp only [one_mul]
  exact ⟨one_div_le_one_div_of_le ha₁ h₁, one_div_le_one_div_of_le ha₂ h₂⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
