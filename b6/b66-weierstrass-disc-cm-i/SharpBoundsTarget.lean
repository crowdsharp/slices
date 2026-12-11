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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b66-weierstrass-disc-cm-i/ (exclude .lake/) -/


namespace SharpBounds

/-- Discriminant magnitude `|-16 * (4*A^3 + 27*B^2)| ≥ C` for `y² = x³ - x` (`A = -1, B = 0`, exact `64`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let A : ℝ := -1
  let B : ℝ := 0
  (∑ j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧
  (C ≤ |-16 * (4 * A ^ 3 + 27 * B ^ 2)|)

theorem target_bound : target_pred (64) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
