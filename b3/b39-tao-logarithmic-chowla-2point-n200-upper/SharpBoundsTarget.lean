module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

private theorem sumBlock1 : (∑ k ∈ Finset.Ico 1 17, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = -899543/720720 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock17 : (∑ k ∈ Finset.Ico 17 33, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 5373411181937/20629078984800 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock33 : (∑ k ∈ Finset.Ico 33 49, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 607929684610393/5471766697116720 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock49 : (∑ k ∈ Finset.Ico 49 65, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = -1193413096291654577/16766244480571185600 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock65 : (∑ k ∈ Finset.Ico 65 81, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 19232855668612991/27173886899552593200 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock81 : (∑ k ∈ Finset.Ico 81 97, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 1222285196644284782341/53033146917834388425120 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock97 : (∑ k ∈ Finset.Ico 97 113, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 13164523921128233669/29690874987587721507600 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock113 : (∑ k ∈ Finset.Ico 113 129, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = -17390733851547061741973/1067844162542439309456000 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock129 : (∑ k ∈ Finset.Ico 129 145, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 22145027475588812309453/385233738195620632958640 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock145 : (∑ k ∈ Finset.Ico 145 161, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = -228253768010681506022497/585217414632718343148472800 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock161 : (∑ k ∈ Finset.Ico 161 177, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 208635635278662893462729/8941972699105447319089200 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock177 : (∑ k ∈ Finset.Ico 177 193, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = 15201876195451350799374119/1373112991578503463739843392 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock193 : (∑ k ∈ Finset.Ico 193 201, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = -283880091723359/9256631357773800 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem closedCorrelation : (∑ k ∈ Finset.Icc 1 200, (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ) : ℝ) = -3407724153947355597529518994420390674015554869118651551909314294702971830171367044286213/3876937802677313386660526055113119625659705549254680853205138182956712851272153908816000 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, show (200:ℕ) + 1 = 201 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 1 ≤ 17 by norm_num) (show 17 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 17 ≤ 33 by norm_num) (show 33 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 33 ≤ 49 by norm_num) (show 49 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 49 ≤ 65 by norm_num) (show 65 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 65 ≤ 81 by norm_num) (show 81 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 81 ≤ 97 by norm_num) (show 97 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 97 ≤ 113 by norm_num) (show 113 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 113 ≤ 129 by norm_num) (show 129 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 129 ≤ 145 by norm_num) (show 145 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 145 ≤ 161 by norm_num) (show 161 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 161 ≤ 177 by norm_num) (show 177 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => (-1 : ℝ) ^ ((Nat.primeFactorsList k).length + (Nat.primeFactorsList (k + 1)).length) / (k:ℝ)) (show 177 ≤ 193 by norm_num) (show 193 ≤ 201 by norm_num)]
  norm_num [sumBlock1, sumBlock17, sumBlock33, sumBlock49, sumBlock65, sumBlock81, sumBlock97, sumBlock113, sumBlock129, sumBlock145, sumBlock161, sumBlock177, sumBlock193]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ta/b39-tao-logarithmic-chowla-2point-n200-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Logarithmic 2-Point Chowla Correlation (1 / log 200) |∑_{n=1}^{200} λ(n) λ(n+1) / n| ≤ C (`(1 / log 200) * |sum_{n=1}^{200} lambda(n) * lambda(n + 1) / n| <= C  (0.165897... -> 0 asymptotically)`). -/
def target_pred (C : ℝ) : Prop :=
  |(((Finset.Icc 1 200).sum (fun n => ((-1 : ℝ) ^ ((Nat.factorization n).sum (fun _ e => e) + (Nat.factorization (n + 1)).sum (fun _ e => e))) / (n : ℝ))))| ≤ C * Real.log 200

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (148408 / 894581) := by
  unfold target_pred
  have he (n : ℕ) : (n.factorization.sum fun _ e => e) = n.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_eq_sum_factorization, ArithmeticFunction.cardFactors_apply]
  simp only [he]
  rw [closedCorrelation]
  have hlog200 : Real.log 200 = (7:ℝ)*Real.log 2 + Real.log (25/16:ℝ) := by
    calc Real.log 200 = Real.log ((2:ℝ)^7 * (25/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo200 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (9/41:ℝ) by norm_num) (by norm_num : (9/41:ℝ) < 1) 12
  rw [show (1+(9/41:ℝ))/(1-(9/41:ℝ)) = (25/16:ℝ) by norm_num] at hlo200
  norm_num [Finset.sum_range_succ] at hlo200
  have hhi200 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (9/41:ℝ) by norm_num) (by norm_num : (9/41:ℝ) < 1) 12
  rw [show (1+(9/41:ℝ))/(1-(9/41:ℝ)) = (25/16:ℝ) by norm_num] at hhi200
  norm_num [Finset.sum_range_succ] at hhi200
  rw [hlog200]
  norm_num [abs_of_nonpos] <;> linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo200, hhi200]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
