module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wi/b127-wiener-star-s12/ (exclude .lake/) -/


namespace SharpBounds

/-- Wiener Index Minimum Among Trees W(S_{12}) = (12-1)² ≤ C (Exact 121) (Minimum Wiener index among all 12-vertex trees (attained by star S_12)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((12 - 1) ^ 2 : ℝ) ≤ C ∧ (12 - 1) + 2 * Nat.choose (12 - 1) 2 = (12 - 1) ^ 2

theorem target_bound : target_pred (121) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.choose]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
