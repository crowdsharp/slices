module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cy/b114-cycle-chrom-n7-k5/ (exclude .lake/) -/


namespace SharpBounds

/-- Cycle Chromatic Polynomial P(C_{7}, 5) ≥ C (Exact 16380) (Exact proper 5-colorings of the 7-cycle C_7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((((5 - 1 : ℤ) ^ 7 + (-1 : ℤ) ^ 7 * (5 - 1 : ℤ)) : ℤ) : ℝ)

theorem target_bound : target_pred (16380) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
