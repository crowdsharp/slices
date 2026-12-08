module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b70-weyl-dim-sl3-decuplet/ (exclude .lake/) -/


namespace SharpBounds

/-- Weyl dimension formula for `sl₃` decuplet `V(3, 0)`: `(a+1)*(b+1)*(a+b+2)/2 ≥ C` (`C = 10`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℝ := 3
  let b : ℝ := 0
  (∑ j ∈ Finset.range 5, (1 : ℕ)) = 5 ∧
  (C ≤ (a + 1) * (b + 1) * (a + b + 2) / 2)

theorem target_bound : target_pred (10) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
