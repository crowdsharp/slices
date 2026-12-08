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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b71-joukowsky-airfoil-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Joukowsky map minimum on `(0, ∞)`: `C ≤ x + 1 / x` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → C ≤ x + 1 / x

theorem target_bound : target_pred (2) := by
  intro x hx
  have h : 0 ≤ (x-1)^2 / x := div_nonneg (sq_nonneg _) hx.le
  field_simp [hx.ne'] at h ⊢
  nlinarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
