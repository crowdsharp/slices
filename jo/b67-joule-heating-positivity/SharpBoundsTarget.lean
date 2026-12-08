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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b67-joule-heating-positivity/ (exclude .lake/) -/


namespace SharpBounds

/-- Joule heating nonnegativity `C ≤ I^2 * R` for all `R ≥ 0` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ I R : ℝ, 0 ≤ R → C ≤ I ^ 2 * R

theorem target_bound : target_pred (0) := by
  intro i r h
  exact mul_nonneg (sq_nonneg i) h

end SharpBounds

#print axioms SharpBounds.target_bound
