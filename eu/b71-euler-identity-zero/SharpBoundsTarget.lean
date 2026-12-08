module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b71-euler-identity-zero/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler's identity `‖Complex.exp (Complex.I * Real.pi) + 1‖ ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let θ : ℝ := Real.pi
  (∑ j ∈ Finset.range 25, (1 : ℕ)) = 25 ∧
  (‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ≤ C)

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm Complex.I,
    Complex.exp_pi_mul_I]

end SharpBounds

#print axioms SharpBounds.target_bound
