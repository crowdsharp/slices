module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b71-de-moivre-unit-circle/ (exclude .lake/) -/


namespace SharpBounds

/-- De Moivre unimodularity `C ≤ ‖Complex.exp (Complex.I * ((n : ℝ) * θ : ℂ))‖` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℤ) (θ : ℝ), C ≤ ‖Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ))‖

theorem target_bound : target_pred (1) := by
  intro n θ
  simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]

end SharpBounds

#print axioms SharpBounds.target_bound
