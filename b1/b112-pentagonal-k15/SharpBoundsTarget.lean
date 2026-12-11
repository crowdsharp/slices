module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b112-pentagonal-k15/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler Pentagonal Number P₅(15) = 15(3·15-1)/2 ≥ C (Exact 330) (Euler Pentagonal Number Theorem exponent at k = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  2 * 330 = 15 * (3 * 15 - 1) ∧ C ≤ ((15 * (3 * 15 - 1) / 2 : ℕ) : ℝ)

theorem target_bound : target_pred (330) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
