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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-75/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(75) = ∑_{n≤75} σ(n) ≥ C (Exact 4644) (Exact summatory σ(n) checkpoint approaching (π²/12)·75²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 75, k * (75 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (4644) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 17, k * (75 / k) : ℕ) = 1139 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 33, k * (75 / k) : ℕ) = 1008 := by rfl
  have h33 : (∑ k ∈ Finset.Ico 33 49, k * (75 / k) : ℕ) = 823 := by rfl
  have h49 : (∑ k ∈ Finset.Ico 49 65, k * (75 / k) : ℕ) = 904 := by rfl
  have h65 : (∑ k ∈ Finset.Ico 65 76, k * (75 / k) : ℕ) = 770 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (75 : ℕ) + 1 = 76 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (75 / k)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 76 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (75 / k)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 76 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (75 / k)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 76 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (75 / k)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 76 by norm_num)]
  norm_num [h1, h17, h33, h49, h65]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
