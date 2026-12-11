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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ne/b59-newton-ineq-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Newton's Log-Concavity (`C · (e_1/3) e_3 ≤ (e_2/3)²`, exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    C * ((a + b + c) / 3) * (a * b * c) ≤ ((a * b + b * c + c * a) / 3) ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a b c _ _ _
  nlinarith only [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
