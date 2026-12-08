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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/k3/b77-k3-surface-euler-noether/ (exclude .lake/) -/


namespace SharpBounds

/-- K3 surface Euler characteristic via Noether's formula `12 * 2 - 0 = 24 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let chiO : ℤ := 2
  let c1sq : ℤ := 0
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ ((12 * chiO - c1sq : ℤ) : ℝ))

theorem target_bound : target_pred (24) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
