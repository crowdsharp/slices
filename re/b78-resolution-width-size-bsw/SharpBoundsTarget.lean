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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b78-resolution-width-size-bsw/ (exclude .lake/) -/


namespace SharpBounds

/-- Ben-Sasson–Wigderson size-width exponent ratio `w^2 / (2 * n) = 1/2 ≥ C` at `w = 2, n = 4`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let w : ℝ := 2
  let n : ℝ := 4
  (∑ j ∈ Finset.range 8, (1 : ℕ)) = 8 ∧
  (C ≤ w ^ 2 / (2 * n))

theorem target_bound : target_pred (1 / 2) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
