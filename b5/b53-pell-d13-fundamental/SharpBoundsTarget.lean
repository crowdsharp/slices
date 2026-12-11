module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b53-pell-d13-fundamental/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Fundamental Solution of Pell's Equation `x² - 13 y² = 1`:
    existence of positive integers `x, y ≥ 1` with `x² = 13 y² + 1` and `x ≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ x ^ 2 = 13 * y ^ 2 + 1 ∧ (x : ℝ) ≤ C

theorem target_bound : target_pred (649) := by
  unfold target_pred
  refine ⟨649, 180, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
