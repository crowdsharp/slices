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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wi/b73-witt-s5-6-12-blocks/ (exclude .lake/) -/


namespace SharpBounds

/-- Small Witt design `S(5, 6, 12)` block count `choose 12 5 / choose 6 5 ≥ C` (`C = 132`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let v : ℕ := 12
  C ≤ (Nat.choose v 5 : ℝ) / (Nat.choose 6 5 : ℝ)

theorem target_bound : target_pred (132) := by
  dsimp only [target_pred]
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 5 ≤ 12),
    Nat.choose_eq_factorial_div_factorial (by decide : 5 ≤ 6)]
  norm_num [Nat.factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
