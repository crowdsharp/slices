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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/4d/b76-4d-600cell-euler/ (exclude .lake/) -/


namespace SharpBounds

/-- 4D 600-cell Euler–Poincaré identity `|120 - 720 + 1200 - 600| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let V : ℤ := 120
  let E : ℤ := 720
  let F : ℤ := 1200
  let K : ℤ := 600
  (∑ j ∈ Finset.range 18, (1 : ℕ)) = 18 ∧
  (|((V - E + F - K : ℤ) : ℝ)| ≤ C)

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
