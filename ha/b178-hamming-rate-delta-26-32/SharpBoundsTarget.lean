import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Asymptotic Hamming Rate Ceiling at δ = 26/32 (δ = 26/32). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (26 : ℝ) / 64
  1 + p * (Real.log p / Real.log 2) + (1 - p) * (Real.log (1 - p) / Real.log 2) ≤ C

end SharpBounds

namespace SharpBounds

private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (w : ℝ) (j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) = w)
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log w := by
  have hL := Real.sum_range_le_log_div h0 h1 10
  push_cast at hL
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  rw [← hfac, Real.log_mul (by positivity) ht.ne', Real.log_pow]
  unfold expansion at hnum
  linarith only [hL,jL,hnum]

private theorem rateUpper (p A B C : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : A ≤ Real.log (1/p)) (hB : B ≤ Real.log (1/(1-p)))
    (hW : 0 ≤ p*A+(1-p)*B)
    (hC : 1-(p*A+(1-p)*B)/(0.6931471808 : ℝ) ≤ C) :
    1 + p*(Real.log p / Real.log 2) + (1-p)*(Real.log (1-p) / Real.log 2) ≤ C := by
  rw [one_div,Real.log_inv] at hA hB
  have ha := mul_le_mul_of_nonneg_left hA hp
  have hb := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hp1)
  have hW' : p*A+(1-p)*B ≤ -(p*Real.log p+(1-p)*Real.log (1-p)) := by
    linarith only [ha,hb]
  have hDen : (p*A+(1-p)*B)/(0.6931471808 : ℝ) ≤ (p*A+(1-p)*B)/Real.log 2 :=
    div_le_div_of_nonneg_left hW (Real.log_pos (by norm_num)) Real.log_two_lt_d9.le
  have hNum := div_le_div_of_nonneg_right hW' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hLin := hDen.trans hNum
  have he : -(p*Real.log p+(1-p)*Real.log (1-p))/Real.log 2 =
      -(p*(Real.log p/Real.log 2)+(1-p)*(Real.log (1-p)/Real.log 2)) := by
    simp only [neg_div, add_div, mul_div_assoc]
  rw [he] at hLin
  linarith only [hLin,hC]

private theorem checkpoint :
    1 + (13/32 : ℝ) * (Real.log (13/32 : ℝ) / Real.log 2) +
      (1 - (13/32 : ℝ)) * (Real.log (1 - (13/32 : ℝ)) / Real.log 2) ≤ (12755299/500000000 : ℝ) := by
  have hA : (90078654507/100000000000 : ℝ) ≤ Real.log (1/(13/32 : ℝ)) := by
    apply logLower (1/(13/32 : ℝ)) 1 (3/29 : ℝ)
    all_goals norm_num [expansion,Finset.sum_range_succ]
  have hB : (52129692363/100000000000 : ℝ) ≤ Real.log (1/(1-(13/32 : ℝ))) := by
    apply logLower (1/(1-(13/32 : ℝ))) 0 (13/51 : ℝ)
    all_goals norm_num [expansion,Finset.sum_range_succ]
  exact rateUpper (13/32 : ℝ) (90078654507/100000000000 : ℝ) (52129692363/100000000000 : ℝ) (12755299/500000000 : ℝ) (by norm_num) (by norm_num) hA hB
    (by norm_num) (by norm_num)

theorem target_bound : target_pred (12755299/500000000 : ℝ) := by
  have h := checkpoint
  norm_num [target_pred] at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
