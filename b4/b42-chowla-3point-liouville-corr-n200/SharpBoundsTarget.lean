module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

private theorem sumBlock1 : (∑ k ∈ Finset.Ico 1 17, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock17 : (∑ k ∈ Finset.Ico 17 33, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = -8 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock33 : (∑ k ∈ Finset.Ico 33 49, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock49 : (∑ k ∈ Finset.Ico 49 65, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock65 : (∑ k ∈ Finset.Ico 65 81, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 6 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock81 : (∑ k ∈ Finset.Ico 81 97, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = -4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock97 : (∑ k ∈ Finset.Ico 97 113, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock113 : (∑ k ∈ Finset.Ico 113 129, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 6 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock129 : (∑ k ∈ Finset.Ico 129 145, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 8 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock145 : (∑ k ∈ Finset.Ico 145 161, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock161 : (∑ k ∈ Finset.Ico 161 177, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock177 : (∑ k ∈ Finset.Ico 177 193, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = -2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock193 : (∑ k ∈ Finset.Ico 193 201, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem closedCorrelation : (∑ k ∈ Finset.Icc 1 200, (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length) : ℤ) = 18 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, show (200:ℕ) + 1 = 201 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 65 ≤ 81 by norm_num) (show 81 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 81 ≤ 97 by norm_num) (show 97 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 97 ≤ 113 by norm_num) (show 113 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 113 ≤ 129 by norm_num) (show 129 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 129 ≤ 145 by norm_num) (show 145 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 145 ≤ 161 by norm_num) (show 161 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 161 ≤ 177 by norm_num) (show 177 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℤ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length + (Nat.primeFactorsList (k + 2)).length)) (show 177 ≤ 193 by norm_num) (show 193 ≤ 201 by norm_num)]
  norm_num [sumBlock1, sumBlock17, sumBlock33, sumBlock49, sumBlock65, sumBlock81, sumBlock97, sumBlock113, sumBlock129, sumBlock145, sumBlock161, sumBlock177, sumBlock193]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b42-chowla-3point-liouville-corr-n200/ (exclude .lake/) -/


namespace SharpBounds

/-- Normalized 3-Point Liouville Correlation |(1/200) ∑_{n=1}^{200} λ(n)λ(n+1)λ(n+2)| ≤ C (`(1 / 200) * |sum_{n=1..200} lambda(n)*lambda(n+1)*lambda(n+2)| <= C  (1/5 = 0.20 -> sharp 9/100 = 0.09)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 200).sum (fun n => ((-1 : ℤ) ^ ((Nat.primeFactorsList n).length + (Nat.primeFactorsList (n + 1)).length + (Nat.primeFactorsList (n + 2)).length)))).natAbs : ℝ) / 200) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (9 / 100) := by
  unfold target_pred
  rw [closedCorrelation]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
