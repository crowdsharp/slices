import Subcubic.WindowParameters
import Oppermann.Window2Constants

/-! Generated rational base-log enclosures, checked using finite series. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic
open scoped BigOperators

theorem log_twenty_three_twenty_bounds :
    (13976194236/10^11:ℝ) < Real.log (23/20) ∧
      Real.log (23/20) < (13976194239/10^11:ℝ) := by
  apply Oppermann.log_bounds_from_series 16 <;>
    norm_num [Finset.sum_range_succ] <;>
    (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_thirty_three_twenty_five_bounds :
    (27763173658/10^11:ℝ) < Real.log (33/25) ∧
      Real.log (33/25) < (27763173661/10^11:ℝ) := by
  apply Oppermann.log_bounds_from_series 24 <;>
    norm_num [Finset.sum_range_succ] <;>
    (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem window_log_ten_identity : Real.log (10:ℝ) = 3*Real.log 2+Real.log (5/4) := by
  have he : (10:ℝ) = 2^3*(5/4) := by norm_num
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num

theorem window_log_primary_base_identity :
    Real.log (230*10^40:ℝ) = 42*Real.log 10+Real.log 2+Real.log (23/20) := by
  have he : (230*10^40:ℝ) = 10^42*(2*(23/20)) := by norm_num
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity)]
  ring

theorem window_log_backup_base_identity :
    Real.log (132*10^40:ℝ) = 42*Real.log 10+Real.log (33/25) := by
  have he : (132*10^40:ℝ) = 10^42*(33/25) := by norm_num
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num

noncomputable def tableLogLower (i : Fin 10) : ℝ :=
  match i.val with
  | 0 => 97541483/10^6
  | 1 => 99011158/10^6
  | 2 => 103616329/10^6
  | 3 => 112826669/10^6
  | 4 => 165786126/10^6
  | 5 => 96986205/10^6
  | 6 => 99011158/10^6
  | 7 => 103616329/10^6
  | 8 => 115129254/10^6
  | _ => 165786126/10^6

noncomputable def tableLogUpper (i : Fin 10) : ℝ :=
  match i.val with
  | 0 => 97541484/10^6
  | 1 => 99011160/10^6
  | 2 => 103616330/10^6
  | 3 => 112826670/10^6
  | 4 => 165786127/10^6
  | 5 => 96986206/10^6
  | 6 => 99011160/10^6
  | 7 => 103616330/10^6
  | 8 => 115129255/10^6
  | _ => 165786127/10^6

theorem tableLogLower_positive (i : Fin 10) : 0 < tableLogLower i := by
  fin_cases i <;> norm_num [tableLogLower]

theorem tableWindow_log_enclosure (i : Fin 10) :
    tableLogLower i ≤ Real.log (tableWindow i).N ∧
      Real.log (tableWindow i).N ≤ tableLogUpper i := by
  have h2 := Oppermann.Window2.log_two_bounds
  have h5 := Oppermann.Window1.log_five_four_bounds
  have h23 := log_twenty_three_twenty_bounds
  have h33 := log_thirty_three_twenty_five_bounds
  fin_cases i
  · change (97541483/10^6:ℝ) ≤ Real.log (230*10^40) ∧ Real.log (230*10^40) ≤ (97541484/10^6:ℝ)
    rw [window_log_primary_base_identity,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (99011158/10^6:ℝ) ≤ Real.log (10^43) ∧ Real.log (10^43) ≤ (99011160/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (103616329/10^6:ℝ) ≤ Real.log (10^45) ∧ Real.log (10^45) ≤ (103616330/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (112826669/10^6:ℝ) ≤ Real.log (10^49) ∧ Real.log (10^49) ≤ (112826670/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (165786126/10^6:ℝ) ≤ Real.log (10^72) ∧ Real.log (10^72) ≤ (165786127/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (96986205/10^6:ℝ) ≤ Real.log (132*10^40) ∧ Real.log (132*10^40) ≤ (96986206/10^6:ℝ)
    rw [window_log_backup_base_identity,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (99011158/10^6:ℝ) ≤ Real.log (10^43) ∧ Real.log (10^43) ≤ (99011160/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (103616329/10^6:ℝ) ≤ Real.log (10^45) ∧ Real.log (10^45) ≤ (103616330/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (115129254/10^6:ℝ) ≤ Real.log (10^50) ∧ Real.log (10^50) ≤ (115129255/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith
  · change (165786126/10^6:ℝ) ≤ Real.log (10^72) ∧ Real.log (10^72) ≤ (165786127/10^6:ℝ)
    rw [Real.log_pow,window_log_ten_identity]
    constructor <;> norm_num at * <;> linarith

end Subcubic
