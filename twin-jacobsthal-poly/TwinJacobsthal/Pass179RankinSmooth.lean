import TwinJacobsthal.Pass179RankinBudgetPage0
import TwinJacobsthal.Pass179RankinBudgetPage1
import TwinJacobsthal.Pass179RankinBudgetPage2
import TwinJacobsthal.Pass179RankinBudgetPage3

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
noncomputable section

theorem rankin_finite_budgets_checked : RankinRowsChecked checkRankinFiniteBudget rankinBlocks :=
  (rankinBudgetPage0.append rankinBudgetPage1).append (rankinBudgetPage2.append rankinBudgetPage3)

def rankinSmoothTerm (x : ℕ) : ℝ :=
  let U := (rankinLength x:ℝ)
  let Y := rankinLogY x
  let η := rankinEta x
  2*(U+2)*Y*Real.exp (-(η/Y)*Real.log (U+2)+(Real.exp η-1+3192/10000+8653/10000))

/-- The corrected smooth majorant includes the logarithm of the actual
rounded length. The factor two covers the replacement of `log(U+2)`. -/
theorem rankin_smooth_term_le {b : RankinBox} {x : ℕ} (h : RankinSmoothInputs b x)
    (hr : RankinRealBounds b) (hU : 40000 ≤ (rankinLength x:ℝ)) :
    rankinSmoothTerm x ≤ (rankinLength x:ℝ)*2*(20001/10000:ℝ)*(q6 (RankinBox.lnYhi b):ℝ)*(q6 (RankinBox.expMainHi b):ℝ) := by
  let U := (rankinLength x:ℝ)
  let Y := rankinLogY x
  let η := rankinEta x
  let A := Real.exp η-1+3192/10000+8653/10000
  have hY := h.logY_pos
  have hs := rankin_smooth_length_correction (s:=η/Y) (A:=A) h.positive h.length_floor
    (div_nonneg h.eta_pos hY.le) h.eta_ratio
  have hm : -(η/Y)*Real.log (x:ℝ)+A ≤ (rankinMainArg b:ℝ) := by
    convert h.main_arg using 1
    dsimp [A,η,Y]
    ring
  have hExp := hs.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hm).trans hr.smooth)
    (by norm_num : (0:ℝ)≤2))
  have hUU : (2:ℝ)*(U+2) ≤ (20001/10000:ℝ)*U := by
    change 40000 ≤ U at hU
    linarith only [hU]
  have hUY := mul_le_mul hUU h.logY_bounds.2 hY.le (by positivity : (0:ℝ)≤(20001/10000:ℝ)*U)
  change 2*(U+2)*Y*Real.exp (-(η/Y)*Real.log (U+2)+A) ≤
    U*2*(20001/10000:ℝ)*(q6 (RankinBox.lnYhi b):ℝ)*(q6 (RankinBox.expMainHi b):ℝ)
  have hObs : 0 ≤ (20001/10000:ℝ)*U*(q6 (RankinBox.lnYhi b):ℝ) := by
    exact mul_nonneg (by positivity) (hY.le.trans h.logY_bounds.2)
  have hh := mul_le_mul hUY hExp (Real.exp_pos _).le hObs
  exact hh.trans_eq (by ring)

theorem rankin_finite_smooth_of_half_index {n x : ℕ} (hn : 10^25 ≤ n) (hU : Real.log (n:ℝ) ≤ 600)
    (hp₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hp₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ)))) :
    ∃ b : RankinBox, RankinSmoothInputs b x ∧ rankinFiniteBudget b ≤ 73/1000 ∧
      rankinSmoothTerm x ≤ (rankinLength x:ℝ)*2*(20001/10000:ℝ)*(q6 (RankinBox.lnYhi b):ℝ)*(q6 (RankinBox.expMainHi b):ℝ) := by
  have hnR : (10:ℝ)^25 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨block,hm,k,b,hb,ha,hb',_,_,_,hreal⟩ := rankin_box_with_real_bounds
    (Real.log_le_log (by positivity) hnR) hU
  obtain ⟨lo,hi,hcert⟩ := rankin_prime_boxes_checked block hm k b hb
  obtain ⟨hF,hBudget⟩ := rankin_finite_budget_of_check (rankin_finite_budgets_checked block hm k b hb)
  have hidx := prime_index_of_box hcert hn ha hb' hp₀ hp₁
  have hInputs := rankin_smooth_inputs_of_box hcert hidx hreal hF
  have hLen := rankin_length_lower hn hp₀ hp₁
  have hHuge : (10:ℝ)^25 ≤ (n:ℝ)*rankinShape (Real.log n) :=
    hnR.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (rankin_shape_ge_one hn))
  have hCount : 40000 ≤ (rankinLength x:ℝ) := by linarith only [hLen,hHuge]
  exact ⟨b,hInputs,hBudget,rankin_smooth_term_le hInputs hreal hCount⟩

end
end TwinJacobsthal.Pass179
