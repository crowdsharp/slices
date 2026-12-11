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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b87-makespan-graham-lpt-43/ (exclude .lake/) -/


namespace SharpBounds

/-- Graham's LPT scheduling ratio on `m = 2` machines: `4/3 - 1/(3*2) = 7/6 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let m : ℝ := 2
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (4 / 3 - 1 / (3 * m) ≤ C)

theorem target_bound : target_pred (7 / 6) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
