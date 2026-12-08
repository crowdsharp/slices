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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b71-complex-exp-modulus/ (exclude .lake/) -/


namespace SharpBounds

/-- Complex exponential modulus law `|‖Complex.exp z‖ - Real.exp z.re| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : ℂ, |‖Complex.exp z‖ - Real.exp z.re| ≤ C

theorem target_bound : target_pred (0) := by
  intro z
  simp only [Complex.norm_exp,sub_self,abs_zero,le_refl]

end SharpBounds

#print axioms SharpBounds.target_bound
