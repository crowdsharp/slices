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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b67-balmer-h-alpha-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- Hydrogen Balmer-α Rydberg factor `1/2^2 - 1/3^2 ≥ C` (exact `5/36`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n1 : ℝ := 2
  let n2 : ℝ := 3
  (∑ j ∈ Finset.range 12, (1 : ℕ)) = 12 ∧
  (C ≤ 1 / n1 ^ 2 - 1 / n2 ^ 2)

theorem target_bound : target_pred (5 / 36) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
