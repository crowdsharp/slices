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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b60-shearer-lll-d2/ (exclude .lake/) -/


namespace SharpBounds

/-- Shearer's sharp LLL constant at degree `d = 2`: `d^d / (d+1)^(d+1) ≥ C` (exact `4/27`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℕ := 2
  (∑ j ∈ Finset.range 19, (1 : ℕ)) = 19 ∧
  (C ≤ ((d : ℝ) ^ d) / (((d : ℝ) + 1) ^ (d + 1)))

theorem target_bound : target_pred (4 / 27) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
