/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ta/b39-tao-logarithmic-chowla-2point-n200-upper/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simproc.Factors

/- @donor: rational-scaled-log-enclosure | Two-sided rational bounds for logarithms via the atanh series and powers of two. -/
section CrowdSharpDonor
namespace CrowdSharpRationalLog

/-- The first `terms` terms of the atanh expansion of the logarithm. -/
def lower (q : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range terms, ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

/-- The lower sum plus a geometric majorant of the remaining terms. -/
def upper (q : ℚ) (terms : ℕ) : ℚ :=
  lower q terms + 2 * ((q - 1) / (q + 1)) ^ (2 * terms + 1) /
    (1 - ((q - 1) / (q + 1)) ^ 2)

private theorem transform {q : ℚ} (hq : 1 ≤ q) :
    let z : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1)
    0 ≤ z ∧ z < 1 ∧ (1 + z) / (1 - z) = (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp
  ring

theorem lower_le_log {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    (lower q terms : ℝ) ≤ Real.log (q : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.sum_range_le_log_div hz₀ hz₁ terms
  rw [ratio] at h
  unfold lower
  push_cast
  linarith only [h]

theorem log_le_upper {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    Real.log (q : ℝ) ≤ (upper q terms : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [ratio] at h
  unfold upper lower
  push_cast
  rw [mul_div_assoc]
  linarith only [h]

theorem scaled_bounds (k terms : ℕ) {q lo hi : ℚ} (hq : 1 ≤ q)
    (hlo : lo ≤ k * lower 2 terms + lower q terms)
    (hhi : k * upper 2 terms + upper q terms ≤ hi) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * q) ∧ Real.log ((2 : ℝ) ^ k * q) ≤ hi := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_pow]
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_le (K := ℝ)).2 hhi
  push_cast at hlo' hhi'
  have h₂ : (1 : ℚ) ≤ 2 := by norm_num
  exact ⟨hlo'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lower_le_log h₂ terms) (Nat.cast_nonneg k))
      (lower_le_log hq terms)),
    (add_le_add (mul_le_mul_of_nonneg_left (log_le_upper h₂ terms) (Nat.cast_nonneg k))
      (log_le_upper hq terms)).trans hhi'⟩

example : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
  have h : (69314718055994 / 10^14 : ℚ) ≤ lower 2 18 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 18)
  norm_num at h' ⊢
  exact h'

end CrowdSharpRationalLog
end CrowdSharpDonor
/- @end_donor -/

/- Exact signed-sum computation from albenweeks, CrowdSharp record 47603. -/
private noncomputable def correlationTerm (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k.primeFactorsList.length + (k + 1).primeFactorsList.length) / (k : ℝ)

private theorem sumBlock1 : (∑ k ∈ Finset.Ico 1 17, correlationTerm k : ℝ) = -899543/720720 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock17 : (∑ k ∈ Finset.Ico 17 33, correlationTerm k : ℝ) = 5373411181937/20629078984800 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock33 : (∑ k ∈ Finset.Ico 33 49, correlationTerm k : ℝ) = 607929684610393/5471766697116720 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock49 : (∑ k ∈ Finset.Ico 49 65, correlationTerm k : ℝ) = -1193413096291654577/16766244480571185600 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock65 : (∑ k ∈ Finset.Ico 65 81, correlationTerm k : ℝ) = 19232855668612991/27173886899552593200 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock81 : (∑ k ∈ Finset.Ico 81 97, correlationTerm k : ℝ) = 1222285196644284782341/53033146917834388425120 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock97 : (∑ k ∈ Finset.Ico 97 113, correlationTerm k : ℝ) = 13164523921128233669/29690874987587721507600 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock113 : (∑ k ∈ Finset.Ico 113 129, correlationTerm k : ℝ) = -17390733851547061741973/1067844162542439309456000 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock129 : (∑ k ∈ Finset.Ico 129 145, correlationTerm k : ℝ) = 22145027475588812309453/385233738195620632958640 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock145 : (∑ k ∈ Finset.Ico 145 161, correlationTerm k : ℝ) = -228253768010681506022497/585217414632718343148472800 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock161 : (∑ k ∈ Finset.Ico 161 177, correlationTerm k : ℝ) = 208635635278662893462729/8941972699105447319089200 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock177 : (∑ k ∈ Finset.Ico 177 193, correlationTerm k : ℝ) = 15201876195451350799374119/1373112991578503463739843392 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem sumBlock193 : (∑ k ∈ Finset.Ico 193 201, correlationTerm k : ℝ) = -283880091723359/9256631357773800 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [correlationTerm, Finset.sum_range_succ, Nat.primeFactorsList_ofNat]
private theorem closedCorrelation : (∑ k ∈ Finset.Icc 1 200, correlationTerm k : ℝ) = -3407724153947355597529518994420390674015554869118651551909314294702971830171367044286213/3876937802677313386660526055113119625659705549254680853205138182956712851272153908816000 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, show (200:ℕ) + 1 = 201 by rfl]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 1 ≤ 17 by norm_num) (show 17 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 17 ≤ 33 by norm_num) (show 33 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 33 ≤ 49 by norm_num) (show 49 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 49 ≤ 65 by norm_num) (show 65 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 65 ≤ 81 by norm_num) (show 81 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 81 ≤ 97 by norm_num) (show 97 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 97 ≤ 113 by norm_num) (show 113 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 113 ≤ 129 by norm_num) (show 129 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 129 ≤ 145 by norm_num) (show 145 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 145 ≤ 161 by norm_num) (show 161 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 161 ≤ 177 by norm_num) (show 177 ≤ 201 by norm_num)]
  rw [← Finset.sum_Ico_consecutive correlationTerm (show 177 ≤ 193 by norm_num) (show 193 ≤ 201 by norm_num)]
  norm_num [sumBlock1, sumBlock17, sumBlock33, sumBlock49, sumBlock65, sumBlock81, sumBlock97, sumBlock113, sumBlock129, sumBlock145, sumBlock161, sumBlock177, sumBlock193]

namespace SharpBounds

/-- Logarithmic 2-Point Chowla Correlation (1 / log 200) |∑_{n=1}^{200} λ(n) λ(n+1) / n| ≤ C (`(1 / log 200) * |sum_{n=1}^{200} lambda(n) * lambda(n + 1) / n| <= C  (0.165897... -> 0 asymptotically)`). -/
def target_pred (C : ℝ) : Prop :=
  |(((Finset.Icc 1 200).sum (fun n => ((-1 : ℝ) ^ ((Nat.factorization n).sum (fun _ e => e) + (Nat.factorization (n + 1)).sum (fun _ e => e))) / (n : ℝ))))| ≤ C * Real.log 200

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (16589665526975462559 / 100000000000000000000) := by
  unfold target_pred
  have he (n : ℕ) : (n.factorization.sum fun _ e => e) = n.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_eq_sum_factorization, ArithmeticFunction.cardFactors_apply]
  simp only [he]
  change |∑ k ∈ Finset.Icc 1 200, correlationTerm k| ≤ _
  rw [closedCorrelation, abs_of_nonpos (by norm_num)]
  have hb := CrowdSharpRationalLog.scaled_bounds 7 26 (q := 25/16)
    (lo := 5.29831736654803667745) (hi := 5.29831736654803667746)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at hb
  have hc := mul_le_mul_of_nonneg_left hb.1 (by norm_num : (0 : ℝ) ≤ 16589665526975462559 / 100000000000000000000)
  linarith only [hc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
