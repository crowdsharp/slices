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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(100) = ∑_{n≤100} σ(n) ≥ C (Exact 8299) (Exact summatory σ(n) checkpoint approaching (π²/12)·100²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 100, k * (100 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (8299) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 17, k * (100 / k) : ℕ) = 1558 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 33, k * (100 / k) : ℕ) = 1439 := by rfl
  have h33 : (∑ k ∈ Finset.Ico 33 49, k * (100 / k) : ℕ) = 1329 := by rfl
  have h49 : (∑ k ∈ Finset.Ico 49 65, k * (100 / k) : ℕ) = 1003 := by rfl
  have h65 : (∑ k ∈ Finset.Ico 65 81, k * (100 / k) : ℕ) = 1160 := by rfl
  have h81 : (∑ k ∈ Finset.Ico 81 97, k * (100 / k) : ℕ) = 1416 := by rfl
  have h97 : (∑ k ∈ Finset.Ico 97 101, k * (100 / k) : ℕ) = 394 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (100 : ℕ) + 1 = 101 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (100 / k)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (100 / k)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (100 / k)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (100 / k)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (100 / k)) (show 65 ≤ 81 by norm_num) (show 81 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (100 / k)) (show 81 ≤ 97 by norm_num) (show 97 ≤ 101 by norm_num)]
  norm_num [h1, h17, h33, h49, h65, h81, h97]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
