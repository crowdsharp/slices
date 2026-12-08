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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b82-doob-l3-maximal-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Doob's `L³` maximal norm constant `p / (p - 1) = 3/2 ≤ C` at `p = 3`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := 3
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (p / (p - 1) ≤ C)

theorem target_bound : target_pred (3 / 2) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
