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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bc/b81-bch-15-7-5-dist/ (exclude .lake/) -/


namespace SharpBounds

/-- Designed minimum distance of double-error-correcting BCH `[15, 7, 5]₂`: `2 * 2 + 1 = 5 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let t : ℕ := 2
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ ((2 * t + 1 : ℕ) : ℝ))

theorem target_bound : target_pred (5) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
