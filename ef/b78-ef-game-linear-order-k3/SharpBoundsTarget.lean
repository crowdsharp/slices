module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ef/b78-ef-game-linear-order-k3/ (exclude .lake/) -/


namespace SharpBounds

/-- Ehrenfeucht–Fraïssé linear-order threshold for quantifier rank `k = 3`: `2^3 - 1 = 7 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℕ := 3
  (∑ j ∈ Finset.range 24, (1 : ℕ)) = 24 ∧
  (C ≤ ((2 ^ k - 1 : ℕ) : ℝ))

theorem target_bound : target_pred (7) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
