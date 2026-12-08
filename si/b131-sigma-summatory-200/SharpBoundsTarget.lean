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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(200) = ∑_{n≤200} σ(n) ≥ C (Exact 33044) (Exact summatory σ(n) checkpoint approaching (π²/12)·200²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 200, k * (200 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (33044) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 17, k * (200 / k) : ℕ) = 3158 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 33, k * (200 / k) : ℕ) = 3037 := by rfl
  have h33 : (∑ k ∈ Finset.Ico 33 49, k * (200 / k) : ℕ) = 2917 := by rfl
  have h49 : (∑ k ∈ Finset.Ico 49 65, k * (200 / k) : ℕ) = 2811 := by rfl
  have h65 : (∑ k ∈ Finset.Ico 65 81, k * (200 / k) : ℕ) = 2451 := by rfl
  have h81 : (∑ k ∈ Finset.Ico 81 97, k * (200 / k) : ℕ) = 2832 := by rfl
  have h97 : (∑ k ∈ Finset.Ico 97 113, k * (200 / k) : ℕ) = 2066 := by rfl
  have h113 : (∑ k ∈ Finset.Ico 113 129, k * (200 / k) : ℕ) = 1928 := by rfl
  have h129 : (∑ k ∈ Finset.Ico 129 145, k * (200 / k) : ℕ) = 2184 := by rfl
  have h145 : (∑ k ∈ Finset.Ico 145 161, k * (200 / k) : ℕ) = 2440 := by rfl
  have h161 : (∑ k ∈ Finset.Ico 161 177, k * (200 / k) : ℕ) = 2696 := by rfl
  have h177 : (∑ k ∈ Finset.Ico 177 193, k * (200 / k) : ℕ) = 2952 := by rfl
  have h193 : (∑ k ∈ Finset.Ico 193 201, k * (200 / k) : ℕ) = 1572 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (200 : ℕ) + 1 = 201 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 65 ≤ 81 by norm_num) (show 81 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 81 ≤ 97 by norm_num) (show 97 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 97 ≤ 113 by norm_num) (show 113 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 113 ≤ 129 by norm_num) (show 129 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 129 ≤ 145 by norm_num) (show 145 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 145 ≤ 161 by norm_num) (show 161 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 161 ≤ 177 by norm_num) (show 177 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (200 / k)) (show 177 ≤ 193 by norm_num) (show 193 ≤ 201 by norm_num)]
  norm_num [h1, h17, h33, h49, h65, h81, h97, h113, h129, h145, h161, h177, h193]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
