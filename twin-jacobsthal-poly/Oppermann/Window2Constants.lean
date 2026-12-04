import Oppermann.Window2Powers
import Oppermann.Window1Constants

/-! Exact series enclosures for Window 2's elementary constants. -/
namespace Oppermann.Window2
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem log_two_bounds :
    (69314718055/10^11 : ℝ) < Real.log 2 ∧ Real.log 2 < 69314718057/10^11 := by
  apply log_bounds_from_series 40 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_s_scaled_bounds :
    (24294617861/10^11 : ℝ) < Real.log (51/40) ∧ Real.log (51/40) < 24294617862/10^11 := by
  apply log_bounds_from_series 20 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_ratio_scaled_bounds :
    (30368241379/10^11 : ℝ) < Real.log (42/31) ∧ Real.log (42/31) < 30368241380/10^11 := by
  apply log_bounds_from_series 22 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_inner_scaled_bounds :
    (39667810292/10^11 : ℝ) < Real.log (313572/210893) ∧ Real.log (313572/210893) < 39667810294/10^11 := by
  apply log_bounds_from_series 24 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem exp_half_error_bounds :
    (46070378099/10^11 : ℝ) < Real.exp (-31/40) ∧ Real.exp (-31/40) < 46070378100/10^11 := by
  apply exp_bounds_from_series 16 <;> norm_num [Finset.sum_range_succ, Nat.factorial] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_base_identity : Real.log (N₀ : ℝ) = 126*Real.log 2 + 42*Real.log (5/4) := by
  have he : (N₀ : ℝ) = (2 : ℝ)^126*(5/4)^42 := by norm_num [N₀]
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num

theorem log_base_enclosure :
    (9670857390/10^8 : ℝ) < Real.log (N₀ : ℝ) ∧ Real.log (N₀ : ℝ) < 9670857391/10^8 := by
  rw [log_base_identity]
  have h := Window1.log_five_four_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem log_s_enclosure :
    (936093359/10^9 : ℝ) < Real.log (51/20) ∧ Real.log (51/20) < 936093360/10^9 := by
  have he : Real.log (51/20) = Real.log 2 + Real.log (51/40) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [he]
  have h := log_s_scaled_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem log_ratio_enclosure :
    (996829594/10^9 : ℝ) < Real.log (84/31) ∧ Real.log (84/31) < 996829595/10^9 := by
  have he : Real.log (84/31) = Real.log 2 + Real.log (42/31) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [he]
  have h := log_ratio_scaled_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem log_inner_enclosure :
    (-989616259/10^9 : ℝ) < Real.log (78393/210893) ∧ Real.log (78393/210893) < -989616258/10^9 := by
  have he : Real.log (78393/210893) = Real.log (313572/210893) - 2*Real.log 2 := by
    have h := Real.log_div (by norm_num : (313572/210893 : ℝ) ≠ 0) (by norm_num : (2 : ℝ)^2 ≠ 0)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  rw [he]
  have h := log_inner_scaled_bounds
  have h2 := log_two_bounds
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]

theorem exp_error_enclosure :
    (212247973/10^9 : ℝ) < Real.exp (-31/20) ∧ Real.exp (-31/20) < 212247974/10^9 := by
  have he : Real.exp (-31/20) = (Real.exp (-31/40))^2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [he]
  have h := exp_half_error_bounds
  constructor <;> nlinarith [h.1,h.2]

theorem squarefree_density_enclosure :
    (1215854/10^6 : ℝ) < 12/Real.pi^2 ∧ 12/Real.pi^2 < 1215855/10^6 := Window1.squarefree_density_enclosure

theorem log_cutoff_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (11512925/10^6 : ℝ) < Real.log (X^(1/(42/5 : ℝ))) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by exact_mod_cast base_pos) hX
  rw [Real.log_rpow hXpos]
  have hlog := Real.log_le_log (by exact_mod_cast base_pos) hX
  have hN := log_base_enclosure.1
  norm_num
  linarith

end Oppermann.Window2
