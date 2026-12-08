module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sq/b73-sqs8-blocks/ (exclude .lake/) -/


namespace SharpBounds

/-- `SQS(8)` block count `choose 8 3 / choose 4 3 ≥ C` (`C = 14`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let v : ℕ := 8
  C ≤ (Nat.choose v 3 : ℝ) / (Nat.choose 4 3 : ℝ)

theorem target_bound : target_pred (14) := by
  dsimp only [target_pred]
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 3 ≤ 8),
    Nat.choose_eq_factorial_div_factorial (by decide : 3 ≤ 4)]
  norm_num [Nat.factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
