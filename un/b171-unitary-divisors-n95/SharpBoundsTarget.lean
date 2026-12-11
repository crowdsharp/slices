module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

set_option maxHeartbeats 400000 in
private theorem factorBlock1 : (∑ k ∈ Finset.Ico 1 17, 2 ^ k.primeFactors.card : ℕ) = 41 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

set_option maxHeartbeats 400000 in
private theorem factorBlock17 : (∑ k ∈ Finset.Ico 17 33, 2 ^ k.primeFactors.card : ℕ) = 52 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

set_option maxHeartbeats 400000 in
private theorem factorBlock33 : (∑ k ∈ Finset.Ico 33 49, 2 ^ k.primeFactors.card : ℕ) = 60 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

set_option maxHeartbeats 400000 in
private theorem factorBlock49 : (∑ k ∈ Finset.Ico 49 65, 2 ^ k.primeFactors.card : ℕ) = 58 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

set_option maxHeartbeats 400000 in
private theorem factorBlock65 : (∑ k ∈ Finset.Ico 65 81, 2 ^ k.primeFactors.card : ℕ) = 68 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

set_option maxHeartbeats 400000 in
private theorem factorBlock81 : (∑ k ∈ Finset.Ico 81 96, 2 ^ k.primeFactors.card : ℕ) = 62 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/un/b171-unitary-divisors-n95/ (exclude .lake/) -/


namespace SharpBounds

/-- Summatory Unitary Divisors ∑_{n≤95} 2^{ω(n)} (N = 95). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 95, 2 ^ n.primeFactors.card : ℕ) : ℝ)

theorem target_bound : target_pred (341) := by
  unfold target_pred
  rw [← Finset.Ico_add_one_right_eq_Icc, show (95:ℕ) + 1 = 96 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => 2 ^ k.primeFactors.card) (show 1 ≤ 17 by norm_num) (show 17 ≤ 96 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => 2 ^ k.primeFactors.card) (show 17 ≤ 33 by norm_num) (show 33 ≤ 96 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => 2 ^ k.primeFactors.card) (show 33 ≤ 49 by norm_num) (show 49 ≤ 96 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => 2 ^ k.primeFactors.card) (show 49 ≤ 65 by norm_num) (show 65 ≤ 96 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => 2 ^ k.primeFactors.card) (show 65 ≤ 81 by norm_num) (show 81 ≤ 96 by norm_num)]
  rw [factorBlock1, factorBlock17, factorBlock33, factorBlock49, factorBlock65, factorBlock81] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
