import Oppermann.BackupWindowPowers
import Oppermann.Window2Constants

/-! Exact series enclosures for backup window's elementary constants. -/
namespace Oppermann.BackupWindow
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem log_two_bounds :
    (69314718055/10^11 : ℝ) < Real.log 2 ∧ Real.log 2 < 69314718057/10^11 := Window2.log_two_bounds

theorem log_three_halves_bounds :
    (40546510810/10^11 : ℝ) < Real.log (3/2) ∧ Real.log (3/2) < 40546510812/10^11 := by
  apply log_bounds_from_series 26 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_s_scaled_bounds :
    (22713557258/10^11 : ℝ) < Real.log (251/200) ∧ Real.log (251/200) < 22713557259/10^11 := by
  apply log_bounds_from_series 20 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_ratio_scaled_bounds :
    (31439222277/10^11 : ℝ) < Real.log (215/157) ∧ Real.log (215/157) < 31439222279/10^11 := by
  apply log_bounds_from_series 22 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_inner_scaled_bounds :
    (38011574018/10^11 : ℝ) < Real.log (629348/430337) ∧ Real.log (629348/430337) < 38011574020/10^11 := by
  apply log_bounds_from_series 24 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem exp_half_error_bounds :
    (47001061473/10^11 : ℝ) < Real.exp (-151/200) ∧ Real.exp (-151/200) < 47001061474/10^11 := by
  apply exp_bounds_from_series 16 <;> norm_num [Finset.sum_range_succ, Nat.factorial] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_base_identity : Real.log (N₀ : ℝ) = 98*Real.log 2 + 32*Real.log (5/4) + 3*Real.log (3/2) := by
  have he : (N₀ : ℝ) = (2 : ℝ)^98*(5/4)^32*(3/2)^3 := by norm_num [N₀]
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num

theorem log_base_enclosure :
    (7628541265/10^8 : ℝ) < Real.log (N₀ : ℝ) ∧ Real.log (N₀ : ℝ) < 7628541267/10^8 := by
  rw [log_base_identity]
  have h := Window1.log_five_four_bounds
  have h2 := log_two_bounds
  have h3 := log_three_halves_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2,h3.1,h3.2]

theorem log_s_enclosure :
    (920282753/10^9 : ℝ) < Real.log (251/100) ∧ Real.log (251/100) < 920282754/10^9 := by
  have he : Real.log (251/100) = Real.log 2 + Real.log (251/200) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [he]
  have h := log_s_scaled_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem log_ratio_enclosure :
    (1007539403/10^9 : ℝ) < Real.log (430/157) ∧ Real.log (430/157) < 1007539404/10^9 := by
  have he : Real.log (430/157) = Real.log 2 + Real.log (215/157) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [he]
  have h := log_ratio_scaled_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem log_inner_enclosure :
    (-1006178621/10^9 : ℝ) < Real.log (157337/430337) ∧ Real.log (157337/430337) < -1006178620/10^9 := by
  have he : Real.log (157337/430337) = Real.log (629348/430337) - 2*Real.log 2 := by
    have h := Real.log_div (by norm_num : (629348/430337 : ℝ) ≠ 0) (by norm_num : (2 : ℝ)^2 ≠ 0)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  rw [he]
  have h := log_inner_scaled_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem exp_error_enclosure :
    (220909977/10^9 : ℝ) < Real.exp (-151/100) ∧ Real.exp (-151/100) < 220909978/10^9 := by
  have he : Real.exp (-151/100) = (Real.exp (-151/200))^2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [he]
  have h := exp_half_error_bounds
  constructor <;> nlinarith [h.1,h.2]

theorem squarefree_density_enclosure :
    (1215854/10^6 : ℝ) < 12/Real.pi^2 ∧ 12/Real.pi^2 < 1215855/10^6 := Window1.squarefree_density_enclosure

theorem log_cutoff_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (8870396/10^6 : ℝ) < Real.log (X^(1/(43/5 : ℝ))) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by exact_mod_cast base_pos) hX
  rw [Real.log_rpow hXpos]
  have hlog := Real.log_le_log (by exact_mod_cast base_pos) hX
  have hN := log_base_enclosure.1
  norm_num
  linarith

end Oppermann.BackupWindow
