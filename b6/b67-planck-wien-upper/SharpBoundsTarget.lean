module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pl/b67-planck-wien-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Planck vs. Wien blackbody comparison `C * exp(-x) ≤ 1 / (exp x - 1)` for all `x > 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → C * Real.exp (-x) ≤ 1 / (Real.exp x - 1)

theorem target_bound : target_pred (1) := by
  intro x hx
  have h := Real.one_lt_exp_iff.mpr hx
  simp only [one_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr h) (by linarith)

end SharpBounds

#print axioms SharpBounds.target_bound
