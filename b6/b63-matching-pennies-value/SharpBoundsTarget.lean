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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b63-matching-pennies-value/ (exclude .lake/) -/


namespace SharpBounds

/-- Matching Pennies minimax value: `∀ p ∈ [0, 1], ∃ q ∈ [0, 1], (2*p - 1)*(2*q - 1) ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ (2 * p - 1) * (2 * q - 1) ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro p _ _
  refine ⟨(1 / 2 : ℝ), ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
