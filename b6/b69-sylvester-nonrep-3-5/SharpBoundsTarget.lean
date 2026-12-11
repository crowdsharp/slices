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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sy/b69-sylvester-nonrep-3-5/ (exclude .lake/) -/


namespace SharpBounds

/-- Sylvester's non-representable count `(a-1)*(b-1)/2 ≥ C` at `(3, 5)` (`C = 4`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℕ := 3
  let b : ℕ := 5
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (C ≤ (((a - 1) * (b - 1) : ℕ) : ℝ) / 2)

theorem target_bound : target_pred (4) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
