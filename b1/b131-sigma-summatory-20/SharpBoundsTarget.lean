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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(20) = ∑_{n≤20} σ(n) ≥ C (Exact 339) (Exact summatory σ(n) checkpoint approaching (π²/12)·20²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 20, k * (20 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (339) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 17, k * (20 / k) : ℕ) = 265 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 21, k * (20 / k) : ℕ) = 74 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (20 : ℕ) + 1 = 21 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (20 / k)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 21 by norm_num)]
  norm_num [h1, h17]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
