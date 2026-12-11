module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

private theorem sumBlock1 : (∑ k ∈ Finset.Ico 1 17, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = -2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock17 : (∑ k ∈ Finset.Ico 17 33, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = 6 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock33 : (∑ k ∈ Finset.Ico 33 49, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = 4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock49 : (∑ k ∈ Finset.Ico 49 65, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = -4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock65 : (∑ k ∈ Finset.Ico 65 81, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock81 : (∑ k ∈ Finset.Ico 81 97, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock97 : (∑ k ∈ Finset.Ico 97 101, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem closedCorrelation : (∑ k ∈ Finset.Icc 1 100, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length) : ℝ) = 6 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, show (100:ℕ) + 1 = 101 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length)) (show 65 ≤ 81 by norm_num) (show 81 ≤ 101 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => ((-1 : ℝ) ^ (Nat.primeFactorsList k).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (k + 1)).length)) (show 81 ≤ 97 by norm_num) (show 97 ≤ 101 by norm_num)]
  norm_num [sumBlock1, sumBlock17, sumBlock33, sumBlock49, sumBlock65, sumBlock81, sumBlock97]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b35-chowla-liouville-2point-sum-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Magnitude of the 2-Point Liouville Correlation |∑_{n=1}^{100} λ(n) λ(n + 1)| = C (`|sum_{n=1}^{100} (-1)^Omega(n) * (-1)^Omega(n+1)| = C = 6`). -/
def target_pred (C : ℝ) : Prop :=
  |(Finset.Icc 1 100).sum (fun n => ((-1 : ℝ) ^ (Nat.primeFactorsList n).length) * ((-1 : ℝ) ^ (Nat.primeFactorsList (n + 1)).length))| = C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (6) := by
  unfold target_pred
  rw [closedCorrelation]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
