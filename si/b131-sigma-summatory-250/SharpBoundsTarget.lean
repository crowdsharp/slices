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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-250/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(250) = ∑_{n≤250} σ(n) ≥ C (Exact 51482) (Exact summatory σ(n) checkpoint approaching (π²/12)·250²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 250, k * (250 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (51482) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 17, k * (250 / k) : ℕ) = 3926 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 33, k * (250 / k) : ℕ) = 3797 := by rfl
  have h33 : (∑ k ∈ Finset.Ico 33 49, k * (250 / k) : ℕ) = 3675 := by rfl
  have h49 : (∑ k ∈ Finset.Ico 49 65, k * (250 / k) : ℕ) = 3588 := by rfl
  have h65 : (∑ k ∈ Finset.Ico 65 81, k * (250 / k) : ℕ) = 3480 := by rfl
  have h81 : (∑ k ∈ Finset.Ico 81 97, k * (250 / k) : ℕ) = 3078 := by rfl
  have h97 : (∑ k ∈ Finset.Ico 97 113, k * (250 / k) : ℕ) = 3344 := by rfl
  have h113 : (∑ k ∈ Finset.Ico 113 129, k * (250 / k) : ℕ) = 3475 := by rfl
  have h129 : (∑ k ∈ Finset.Ico 129 145, k * (250 / k) : ℕ) = 2184 := by rfl
  have h145 : (∑ k ∈ Finset.Ico 145 161, k * (250 / k) : ℕ) = 2440 := by rfl
  have h161 : (∑ k ∈ Finset.Ico 161 177, k * (250 / k) : ℕ) = 2696 := by rfl
  have h177 : (∑ k ∈ Finset.Ico 177 193, k * (250 / k) : ℕ) = 2952 := by rfl
  have h193 : (∑ k ∈ Finset.Ico 193 209, k * (250 / k) : ℕ) = 3208 := by rfl
  have h209 : (∑ k ∈ Finset.Ico 209 225, k * (250 / k) : ℕ) = 3464 := by rfl
  have h225 : (∑ k ∈ Finset.Ico 225 241, k * (250 / k) : ℕ) = 3720 := by rfl
  have h241 : (∑ k ∈ Finset.Ico 241 251, k * (250 / k) : ℕ) = 2455 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (250 : ℕ) + 1 = 251 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 65 ≤ 81 by norm_num) (show 81 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 81 ≤ 97 by norm_num) (show 97 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 97 ≤ 113 by norm_num) (show 113 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 113 ≤ 129 by norm_num) (show 129 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 129 ≤ 145 by norm_num) (show 145 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 145 ≤ 161 by norm_num) (show 161 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 161 ≤ 177 by norm_num) (show 177 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 177 ≤ 193 by norm_num) (show 193 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 193 ≤ 209 by norm_num) (show 209 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 209 ≤ 225 by norm_num) (show 225 ≤ 251 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => k * (250 / k)) (show 225 ≤ 241 by norm_num) (show 241 ≤ 251 by norm_num)]
  norm_num [h1, h17, h33, h49, h65, h81, h97, h113, h129, h145, h161, h177, h193, h209, h225, h241]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
