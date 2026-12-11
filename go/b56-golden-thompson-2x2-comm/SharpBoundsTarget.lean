module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/go/b56-golden-thompson-2x2-comm/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Golden–Thompson Trace Inequality (Diagonal/Commuting):
    `∑ exp(a_i + b_i) ≤ C · ∑ exp(a_i) exp(b_i)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∑ i : Fin n, Real.exp (a i + b i)) ≤ C * ∑ i : Fin n, Real.exp (a i) * Real.exp (b i)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n a b
  simp only [one_mul, Real.exp_add, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
