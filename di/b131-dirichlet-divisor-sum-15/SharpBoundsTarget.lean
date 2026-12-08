module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b131-dirichlet-divisor-sum-15/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Divisor Summatory D(15) = ∑_{k≤15} ⌊15/k⌋ ≥ C (Exact 45) (Exact lattice points under hyperbola xy ≤ 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 15, 15 / k : ℕ) : ℝ)

theorem target_bound : target_pred (45) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 16, 15 / k : ℕ) = 45 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc]
  norm_num [h1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
