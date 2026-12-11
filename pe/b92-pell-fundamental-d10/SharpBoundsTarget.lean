module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b92-pell-fundamental-d10/ (exclude .lake/) -/


namespace SharpBounds

/-- Fundamental Pell Solution x² - 10y² = 1: x₁ ≤ C (Exact 19) (Minimal positive Pell solution (x₁, y₁) = (19, 6) for D = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - 10 * (y : ℤ) ^ 2 = 1 ∧ (x : ℝ) ≤ C

theorem target_bound : target_pred (29) := by
  unfold target_pred
  refine ⟨19, 6, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
