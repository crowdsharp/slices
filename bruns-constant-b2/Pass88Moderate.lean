import Pass76Bridge
import Pass52CutoffRepair

namespace TwinBrunSieve.Certificate88
open Certificate76

theorem summatory_mono : Monotone (fun u : ℝ => (fiveRoughJ u : ℝ)) := by
  intro u v huv
  unfold fiveRoughJ
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono huv)⟩
  · intro n _ _
    exact Certificate52.fiveRoughSieve_nonneg_real n

theorem polynomial_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    actualSievePolynomialAt a ≤ actualSievePolynomialAt b := by
  rw [actualSievePolynomialAt_coefficients,actualSievePolynomialAt_coefficients]
  have hl := Real.log_le_log (zero_lt_one.trans_le ha) hab
  have h1 : 0 ≤ actualSieveA1 := le_trans (by norm_num) Certificate74.linear_coefficient_enclosure.1
  exact add_le_add_right (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg ha) hl 2) laurent_leading_coefficient_pos.le)
    (mul_le_mul_of_nonneg_left hl h1)) _

theorem error_on_cell {a b u E : ℝ} (ha : 1 ≤ a) (hal : a ≤ u) (hub : u ≤ b)
    (hl : actualSievePolynomialAt b - (fiveRoughJ a : ℝ) ≤ E)
    (hh : (fiveRoughJ b : ℝ) - actualSievePolynomialAt a ≤ E) :
    |actualSieveError u| ≤ E := by
  apply abs_le.mpr
  unfold actualSieveError
  have h1 := summatory_mono hal
  have h2 := summatory_mono hub
  dsimp only at h1 h2
  have h3 := polynomial_mono ha hal
  have h4 := polynomial_mono (ha.trans hal) hub
  constructor <;> linarith only [hl,hh,h1,h2,h3,h4]

theorem error_after_table {u : ℝ} (hu : 3002000 ≤ u) :
    |actualSieveError u| < 909/1000 := by
  have hu0 : 0 < u := by linarith
  have hr := actual_remainder hu0
  have hm := mul_le_mul_of_nonneg_left Certificate75.absolute_mass_upper
    (by norm_num : (0:ℝ) ≤ 10503/10000)
  have hpow : (3899/10:ℝ) < u^(2/5:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg hu0.le _)
    rw [← Real.rpow_mul_natCast hu0.le]
    norm_num
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3002000) hu 2]
  have hrec : u^(-(2/5:ℝ)) < 1/(3899/10) := by
    rw [Real.rpow_neg hu0.le,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hpow
  exact hr.trans_lt ((mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hu0.le _)).trans_lt
    ((mul_lt_mul_of_pos_left hrec (by norm_num : (0:ℝ)<10503/10000*(3374/10))).trans_le (by norm_num)))

end TwinBrunSieve.Certificate88
