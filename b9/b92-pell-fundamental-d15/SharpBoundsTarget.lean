module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b92-pell-fundamental-d15/ (exclude .lake/) -/


namespace SharpBounds

/-- Fundamental Pell Solution x² - 15y² = 1: x₁ ≤ C (Exact 4) (Minimal positive Pell solution (x₁, y₁) = (4, 1) for D = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 ∧ (x : ℝ) ≤ C

theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨4, 1, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
