module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ge/b136-gen-petersen-edges-n13/ (exclude .lake/) -/


namespace SharpBounds

/-- Generalized Petersen Graph GP(13, k) Cubic Edge Count 3n ≥ C (Exact 39) (Exact edge count of 3-regular generalized Petersen graph on 26 vertices). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 * 13 : ℕ) : ℝ) ∧ 2 * (3 * 13) = 3 * (2 * 13)

theorem target_bound : target_pred (39) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
