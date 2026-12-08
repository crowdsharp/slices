module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b66-elliptic-chord-vieta/ (exclude .lake/) -/


namespace SharpBounds

/-- Vieta's chord rule on `y² = x³ + Ax + B`: if `x3 = lam^2 - x1 - x2`, then `|x1 + x2 + x3 - lam^2| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ lam x1 x2 : ℝ, let x3 := lam ^ 2 - x1 - x2; |x1 + x2 + x3 - lam ^ 2| ≤ C

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
