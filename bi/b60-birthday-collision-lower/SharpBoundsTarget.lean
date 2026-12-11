module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b60-birthday-collision-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact birthday paradox collision probability for `k = 23, N = 365`: `1 - ∏_{j<23} (1 - j/365) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 365
  C ≤ 1 - ∏ j ∈ Finset.range 23, (1 - (j : ℝ) / (N : ℝ))

theorem target_bound : target_pred (507297 / 1000000) := by
  norm_num [target_pred, Finset.prod_range_succ, Finset.prod_range_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
