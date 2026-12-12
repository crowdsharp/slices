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

private abbrev liouvilleTriple (k : ℕ) : ℤ :=
  (-1) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length +
    (Nat.primeFactorsList (k + 2)).length)

private abbrev correlationBlock (a b : ℕ) : ℤ := ∑ k ∈ Finset.Ico a b, liouvilleTriple k

private theorem joinBlocks (a b c : ℕ) (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    correlationBlock a b + correlationBlock b c = correlationBlock a c :=
  Finset.sum_Ico_consecutive _ hab hbc

private theorem sumBlock1 : correlationBlock 1 17 = 4 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock17 : correlationBlock 17 33 = -8 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock33 : correlationBlock 33 49 = 2 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock49 : correlationBlock 49 65 = 0 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock65 : correlationBlock 65 81 = 6 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock81 : correlationBlock 81 97 = -4 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock97 : correlationBlock 97 113 = 4 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock113 : correlationBlock 113 129 = 6 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock129 : correlationBlock 129 145 = 8 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock145 : correlationBlock 145 161 = 0 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock161 : correlationBlock 161 177 = 0 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock177 : correlationBlock 177 193 = -2 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem sumBlock193 : correlationBlock 193 201 = 2 := by
  rw [correlationBlock, Finset.sum_Ico_eq_sum_range]
  norm_num [liouvilleTriple, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]

private theorem closedCorrelation : (∑ k ∈ Finset.Icc 1 200, liouvilleTriple k) = 18 := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  change correlationBlock 1 201 = 18
  rw [← joinBlocks 1 193 201, ← joinBlocks 1 177 193, ← joinBlocks 1 161 177,
    ← joinBlocks 1 145 161, ← joinBlocks 1 129 145, ← joinBlocks 1 113 129,
    ← joinBlocks 1 97 113, ← joinBlocks 1 81 97, ← joinBlocks 1 65 81,
    ← joinBlocks 1 49 65, ← joinBlocks 1 33 49, ← joinBlocks 1 17 33]
  norm_num [sumBlock1, sumBlock17, sumBlock33, sumBlock49, sumBlock65, sumBlock81,
    sumBlock97, sumBlock113, sumBlock129, sumBlock145, sumBlock161, sumBlock177, sumBlock193]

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
