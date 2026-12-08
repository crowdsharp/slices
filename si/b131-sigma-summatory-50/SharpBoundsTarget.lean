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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-50/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(50) = ∑_{n≤50} σ(n) ≥ C (Exact 2080) (Exact summatory σ(n) checkpoint approaching (π²/12)·50²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 50, k * (50 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (2080) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 17, k * (50 / k) : ℕ) = 752 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 33, k * (50 / k) : ℕ) = 581 := by rfl
  have h33 : (∑ k ∈ Finset.Ico 33 49, k * (50 / k) : ℕ) = 648 := by rfl
  have h49 : (∑ k ∈ Finset.Ico 49 51, k * (50 / k) : ℕ) = 99 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (50 : ℕ) + 1 = 51 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (50 / k)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 51 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (50 / k)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 51 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (50 / k)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 51 by norm_num)]
  norm_num [h1, h17, h33, h49]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
