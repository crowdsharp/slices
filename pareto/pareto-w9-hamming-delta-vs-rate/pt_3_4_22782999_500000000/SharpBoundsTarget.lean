import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Distance δ vs. Asymptotic Hamming Rate 1 - H₂(δ/2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ ∃ k ∈ ({8, 16, 24} : Finset ℕ), x ≤ ((k : ℝ) / 32) ∧ 1 + ((k : ℝ) / 64) * (Real.log ((k : ℝ) / 64) / Real.log 2) + (1 - (k : ℝ) / 64) * (Real.log (1 - (k : ℝ) / 64) / Real.log 2) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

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
    1 + (3/8 : ℝ) * (Real.log (3/8 : ℝ) / Real.log 2) +
      (1 - (3/8 : ℝ)) * (Real.log (1 - (3/8 : ℝ)) / Real.log 2) ≤ (22782999/500000000 : ℝ) := by
  have hA : (3923317011/4000000000 : ℝ) ≤ Real.log (1/(3/8 : ℝ)) := by
    apply logLower (1/(3/8 : ℝ)) 1 (1/7 : ℝ)
    all_goals norm_num [expansion,Finset.sum_range_succ]
  have hB : (11750090731/25000000000 : ℝ) ≤ Real.log (1/(1-(3/8 : ℝ))) := by
    apply logLower (1/(1-(3/8 : ℝ))) 0 (3/13 : ℝ)
    all_goals norm_num [expansion,Finset.sum_range_succ]
  exact rateUpper (3/8 : ℝ) (3923317011/4000000000 : ℝ) (11750090731/25000000000 : ℝ) (22782999/500000000 : ℝ) (by norm_num) (by norm_num) hA hB
    (by norm_num) (by norm_num)

theorem target_point : pareto_pred (3/4 : ℝ) (22782999/500000000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 24, by simp, by norm_num, ?_⟩
  have h := checkpoint
  norm_num at h ⊢
  exact h

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
