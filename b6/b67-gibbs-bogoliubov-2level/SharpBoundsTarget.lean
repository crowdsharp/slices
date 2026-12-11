module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gi/b67-gibbs-bogoliubov-2level/ (exclude .lake/) -/


namespace SharpBounds

/-- 2-level Helmholtz free-energy bound `F ≤ E_ground`: `C ≤ log(exp(-a) + exp(-b)) + min a b` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, C ≤ Real.log (Real.exp (-a) + Real.exp (-b)) + min a b

theorem target_bound : target_pred (0) := by
  intro a b
  have h : Real.exp (-min a b) ≤ Real.exp (-a)+Real.exp (-b) := by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right hba]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hl := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hl
  linarith only [hl]

end SharpBounds

#print axioms SharpBounds.target_bound
