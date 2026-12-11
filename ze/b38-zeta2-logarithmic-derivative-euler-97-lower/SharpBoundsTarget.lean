import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Truncated Zeta Logarithmic Derivative ∑_{p≤97} log(p) / (p² − 1) ≥ C (Lower Bound on −ζ'(2)/ζ(2)) (`sum_{p <= 97 prime} log(p) / (p^2 - 1) >= C  (approx 0.5653 vs -zeta'(2)/zeta(2) = 0.569961...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 97).filter Nat.Prime).sum (fun p => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)))

end SharpBounds

namespace SharpBounds
private def logTable : List (ℕ × ℕ) := [(2,693147180),(3,1098612288),(5,1609437911),(7,1945910148),(11,2397895272),(13,2564949356),(17,2833213343),(19,2944438978),(23,3135494214),(29,3367295828),(31,3433987202),(37,3610917911),(41,3713572065),(43,3761200114),(47,3850147600),(53,3970291912),(59,4077537442),(61,4110873862),(67,4204692617),(71,4262679875),(73,4290459439),(79,4369447850),(83,4418840606),(89,4488636368),(97,4574710976)]

private def logLower (p : ℕ) : ℕ := ((logTable.lookup p).getD 0)
private theorem logLower2 : (693147180/1000000000 : ℝ) ≤ Real.log 2 := by
  have hb := Real.sum_range_le_log_div (x := (0 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (0 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (0 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (0 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(0:ℝ))/(1-(0:ℝ)) = (2/2:ℝ) by norm_num] at hb
  have he : Real.log 2 = 1 * Real.log 2 + Real.log (2/2) := by
    rw [show (2 : ℝ) = 2^1*(2/2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower3 : (1098612288/1000000000 : ℝ) ≤ Real.log 3 := by
  have hb := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (1/5 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (278689205852128/1374664306640625 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (1/5 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hb
  have he : Real.log 3 = 1 * Real.log 2 + Real.log (3/2) := by
    rw [show (3 : ℝ) = 2^1*(3/2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower5 : (1609437911/1000000000 : ℝ) ≤ Real.log 5 := by
  have hb := Real.sum_range_le_log_div (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (1/9 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (344919162585770624/3091455348401154735 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (1/9 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hb
  have he : Real.log 5 = 2 * Real.log 2 + Real.log (5/4) := by
    rw [show (5 : ℝ) = 2^2*(5/4) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower7 : (1945910148/1000000000 : ℝ) ≤ Real.log 7 := by
  have hb := Real.sum_range_le_log_div (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (3/11 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (531816290822821632/1900647917084121205 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (3/11 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hb
  have he : Real.log 7 = 2 * Real.log 2 + Real.log (7/4) := by
    rw [show (7 : ℝ) = 2^2*(7/4) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower11 : (2397895272/1000000000 : ℝ) ≤ Real.log 11 := by
  have hb := Real.sum_range_le_log_div (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (3/19 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (12098302579483180047552/75981540784523365486495 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (3/19 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hb
  have he : Real.log 11 = 3 * Real.log 2 + Real.log (11/8) := by
    rw [show (11 : ℝ) = 2^3*(11/8) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower13 : (2564949356/1000000000 : ℝ) ≤ Real.log 13 := by
  have hb := Real.sum_range_le_log_div (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (5/21 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (7094355432660129581120/29224474672086271707129 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (5/21 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hb
  have he : Real.log 13 = 3 * Real.log 2 + Real.log (13/8) := by
    rw [show (13 : ℝ) = 2^3*(13/8) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower17 : (2833213343/1000000000 : ℝ) ≤ Real.log 17 := by
  have hb := Real.sum_range_le_log_div (x := (1/33 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (1/33 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (2480052053759700135579328/81816660605951299041818805 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (1/33 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(1/33:ℝ))/(1-(1/33:ℝ)) = (17/16:ℝ) by norm_num] at hb
  have he : Real.log 17 = 4 * Real.log 2 + Real.log (17/16) := by
    rw [show (17 : ℝ) = 2^4*(17/16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower19 : (2944438978/1000000000 : ℝ) ≤ Real.log 19 := by
  have hb := Real.sum_range_le_log_div (x := (3/35 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (3/35 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (8901165934143955498464192/103592116687293853759765625 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (3/35 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(3/35:ℝ))/(1-(3/35:ℝ)) = (19/16:ℝ) by norm_num] at hb
  have he : Real.log 19 = 4 * Real.log 2 + Real.log (19/16) := by
    rw [show (19 : ℝ) = 2^4*(19/16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower23 : (3135494214/1000000000 : ℝ) ≤ Real.log 23 := by
  have hb := Real.sum_range_le_log_div (x := (7/39 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (7/39 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (21989562893383215867915584/121186167064237763689178835 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (7/39 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(7/39:ℝ))/(1-(7/39:ℝ)) = (23/16:ℝ) by norm_num] at hb
  have he : Real.log 23 = 4 * Real.log 2 + Real.log (23/16) := by
    rw [show (23 : ℝ) = 2^4*(23/16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower29 : (3367295828/1000000000 : ℝ) ≤ Real.log 29 := by
  have hb := Real.sum_range_le_log_div (x := (13/45 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (13/45 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (2157957187016946362682649664/7257210008829333343505859375 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (13/45 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(13/45:ℝ))/(1-(13/45:ℝ)) = (29/16:ℝ) by norm_num] at hb
  have he : Real.log 29 = 4 * Real.log 2 + Real.log (29/16) := by
    rw [show (29 : ℝ) = 2^4*(29/16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower31 : (3433987202/1000000000 : ℝ) ≤ Real.log 31 := by
  have hb := Real.sum_range_le_log_div (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (15/47 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (3993329482269930620934404160/12075411699171188606954058343 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (15/47 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(15/47:ℝ))/(1-(15/47:ℝ)) = (31/16:ℝ) by norm_num] at hb
  have he : Real.log 31 = 4 * Real.log 2 + Real.log (31/16) := by
    rw [show (31 : ℝ) = 2^4*(31/16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower37 : (3610917911/1000000000 : ℝ) ≤ Real.log 37 := by
  have hb := Real.sum_range_le_log_div (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (5/69 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (834016229609548564773634821440/11489250362394760339871491651647 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (5/69 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(5/69:ℝ))/(1-(5/69:ℝ)) = (37/32:ℝ) by norm_num] at hb
  have he : Real.log 37 = 5 * Real.log 2 + Real.log (37/32) := by
    rw [show (37 : ℝ) = 2^5*(37/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower41 : (3713572065/1000000000 : ℝ) ≤ Real.log 41 := by
  have hb := Real.sum_range_le_log_div (x := (9/73 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (9/73 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (5525628287029558783830113955264/44590976554632012370764723109285 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (9/73 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(9/73:ℝ))/(1-(9/73:ℝ)) = (41/32:ℝ) by norm_num] at hb
  have he : Real.log 41 = 5 * Real.log 2 + Real.log (41/32) := by
    rw [show (41 : ℝ) = 2^5*(41/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower43 : (3761200114/1000000000 : ℝ) ≤ Real.log 43 := by
  have hb := Real.sum_range_le_log_div (x := (11/75 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (11/75 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (2694799713676847515386371383616/18241124278865754604339599609375 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (11/75 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(11/75:ℝ))/(1-(11/75:ℝ)) = (43/32:ℝ) by norm_num] at hb
  have he : Real.log 43 = 5 * Real.log 2 + Real.log (43/32) := by
    rw [show (43 : ℝ) = 2^5*(43/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower47 : (3850147600/1000000000 : ℝ) ≤ Real.log 47 := by
  have hb := Real.sum_range_le_log_div (x := (15/79 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (15/79 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (5605405655679830752946125227840/29163553927053138501941321488199 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (15/79 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(15/79:ℝ))/(1-(15/79:ℝ)) = (47/32:ℝ) by norm_num] at hb
  have he : Real.log 47 = 5 * Real.log 2 + Real.log (47/32) := by
    rw [show (47 : ℝ) = 2^5*(47/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower53 : (3970291912/1000000000 : ℝ) ≤ Real.log 53 := by
  have hb := Real.sum_range_le_log_div (x := (21/85 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (21/85 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (15756846931397281267129225717056/62458266657394967407073974609375 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (21/85 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(21/85:ℝ))/(1-(21/85:ℝ)) = (53/32:ℝ) by norm_num] at hb
  have he : Real.log 53 = 5 * Real.log 2 + Real.log (53/32) := by
    rw [show (53 : ℝ) = 2^5*(53/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower59 : (4077537442/1000000000 : ℝ) ≤ Real.log 59 := by
  have hb := Real.sum_range_le_log_div (x := (27/91 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (27/91 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (4088501347006947520872813256128/13365449653916666332298794326805 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (27/91 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(27/91:ℝ))/(1-(27/91:ℝ)) = (59/32:ℝ) by norm_num] at hb
  have he : Real.log 59 = 5 * Real.log 2 + Real.log (59/32) := by
    rw [show (59 : ℝ) = 2^5*(59/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower61 : (4110873862/1000000000 : ℝ) ≤ Real.log 61 := by
  have hb := Real.sum_range_le_log_div (x := (29/93 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (29/93 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (1630767946021525731241206452732992/5055563443704986565148927334558355 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (29/93 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(29/93:ℝ))/(1-(29/93:ℝ)) = (61/32:ℝ) by norm_num] at hb
  have he : Real.log 61 = 5 * Real.log 2 + Real.log (61/32) := by
    rw [show (61 : ℝ) = 2^5*(61/32) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower67 : (4204692617/1000000000 : ℝ) ≤ Real.log 67 := by
  have hb := Real.sum_range_le_log_div (x := (3/131 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (3/131 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (6582629536780243993558547571999552/287391233662938832922177893017062255 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (3/131 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(3/131:ℝ))/(1-(3/131:ℝ)) = (67/64:ℝ) by norm_num] at hb
  have he : Real.log 67 = 6 * Real.log 2 + Real.log (67/64) := by
    rw [show (67 : ℝ) = 2^6*(67/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower71 : (4262679875/1000000000 : ℝ) ≤ Real.log 71 := by
  have hb := Real.sum_range_le_log_div (x := (7/135 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (7/135 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (10036626586676062093700850431484224/193389915635728097033362884521484375 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (7/135 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(7/135:ℝ))/(1-(7/135:ℝ)) = (71/64:ℝ) by norm_num] at hb
  have he : Real.log 71 = 6 * Real.log 2 + Real.log (71/64) := by
    rw [show (71 : ℝ) = 2^6*(71/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower73 : (4290459439/1000000000 : ℝ) ≤ Real.log 73 := by
  have hb := Real.sum_range_le_log_div (x := (9/137 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (9/137 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (37013525559827903916072959454512064/562616661258596816284391871252324965 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (9/137 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(9/137:ℝ))/(1-(9/137:ℝ)) = (73/64:ℝ) by norm_num] at hb
  have he : Real.log 73 = 6 * Real.log 2 + Real.log (73/64) := by
    rw [show (73 : ℝ) = 2^6*(73/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower79 : (4369447850/1000000000 : ℝ) ≤ Real.log 79 := by
  have hb := Real.sum_range_le_log_div (x := (15/143 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (15/143 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (157577539453106163385994794403520/1496713245251111814466916391664649 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (15/143 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(15/143:ℝ))/(1-(15/143:ℝ)) = (79/64:ℝ) by norm_num] at hb
  have he : Real.log 79 = 6 * Real.log 2 + Real.log (79/64) := by
    rw [show (79 : ℝ) = 2^6*(79/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower83 : (4418840606/1000000000 : ℝ) ≤ Real.log 83 := by
  have hb := Real.sum_range_le_log_div (x := (19/147 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (19/147 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (90169511036923716257701970532846656/693724955507504299499293577587418235 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (19/147 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(19/147:ℝ))/(1-(19/147:ℝ)) = (83/64:ℝ) by norm_num] at hb
  have he : Real.log 83 = 6 * Real.log 2 + Real.log (83/64) := by
    rw [show (83 : ℝ) = 2^6*(83/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower89 : (4488636368/1000000000 : ℝ) ≤ Real.log 89 := by
  have hb := Real.sum_range_le_log_div (x := (25/153 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (25/153 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (291800432517361397653435644548660800/1769810610395354813690204493667945971 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (25/153 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(25/153:ℝ))/(1-(25/153:ℝ)) = (89/64:ℝ) by norm_num] at hb
  have he : Real.log 89 = 6 * Real.log 2 + Real.log (89/64) := by
    rw [show (89 : ℝ) = 2^6*(89/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

private theorem logLower97 : (4574710976/1000000000 : ℝ) ≤ Real.log 97 := by
  have hb := Real.sum_range_le_log_div (x := (33/161 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8,
      (33/161 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (17107443776862037695505334082269376/82281366770546621912213166562076065 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8,
      (33/161 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at hb
  rw [hp, show (1+(33/161:ℝ))/(1-(33/161:ℝ)) = (97/64:ℝ) by norm_num] at hb
  have he : Real.log 97 = 6 * Real.log 2 + Real.log (97/64) := by
    rw [show (97 : ℝ) = 2^6*(97/64) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [hb, Real.log_two_gt_d9]

theorem target_bound : target_pred (11201369/20000000 : ℝ) := by
  let F : Finset ℕ := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).toFinset
  have hF : F = (Finset.Icc 2 97).filter Nat.Prime := by decide +kernel
  have hterm : ∀ p ∈ F, ((logLower p : ℕ) : ℝ)/1000000000 ≤ Real.log (p : ℝ) := by
    intro p hp
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact logLower2
    · exact logLower3
    · exact logLower5
    · exact logLower7
    · exact logLower11
    · exact logLower13
    · exact logLower17
    · exact logLower19
    · exact logLower23
    · exact logLower29
    · exact logLower31
    · exact logLower37
    · exact logLower41
    · exact logLower43
    · exact logLower47
    · exact logLower53
    · exact logLower59
    · exact logLower61
    · exact logLower67
    · exact logLower71
    · exact logLower73
    · exact logLower79
    · exact logLower83
    · exact logLower89
    · exact logLower97
  have hq : (11201369/20000000 : ℚ) ≤ ∑ p ∈ F, (((logLower p : ℕ) : ℚ)/1000000000) / ((p : ℚ)^2 - 1) := by
    decide +kernel
  have hr : (11201369/20000000 : ℝ) ≤ ∑ p ∈ F, (((logLower p : ℕ) : ℝ)/1000000000) / ((p : ℝ)^2 - 1) := by
    have hC : ((11201369/20000000 : ℚ) : ℝ) ≤
      ((∑ p ∈ F, (((logLower p : ℕ) : ℚ)/1000000000) / ((p : ℚ)^2 - 1) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_ofNat] using hC
  refine hr.trans ?_
  rw [← hF]
  apply Finset.sum_le_sum
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp ((Finset.mem_filter.mp (hF ▸ hp)).1)).1
  have hh : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  exact div_le_div_of_nonneg_right (hterm p hp) (by nlinarith)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
