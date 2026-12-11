module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b71-residue-simple-pole-i/ (exclude .lake/) -/


namespace SharpBounds

/-- Residue magnitude of `1 / (z^2 + 1)` at `z = i`: `‖1 / (2 * Complex.I)‖ ≥ C` (`1/2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let z : ℂ := Complex.I
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (C ≤ ‖1 / (2 * z)‖)

theorem target_bound : target_pred (1 / 2) := by
  dsimp only [target_pred]
  norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul,norm_div,norm_mul,Complex.norm_I]

end SharpBounds

#print axioms SharpBounds.target_bound
