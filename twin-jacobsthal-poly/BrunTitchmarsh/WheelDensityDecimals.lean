import BrunTitchmarsh.ExactWheelDensities
import BrunTitchmarsh.PiRatioEnclosures

/-! Generated rational enclosures and nearest-decimal certificates.
Each rational inequality is checked by the Lean kernel. -/
namespace BrunTitchmarsh

theorem upsilonDensity_1_decimal_bounds :
    (1519817754634/1000000000000 : ℝ) < upsilonDensity 1 ∧ upsilonDensity 1 < 1519817754636/1000000000000 := by
  rw [upsilonDensity_1_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_1_rounded :
    |upsilonDensity 1-(1519818/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_1_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_1_decimal_bounds :
    (2309846007303/1000000000000 : ℝ) < wheelAsymptoticB 1 ∧ wheelAsymptoticB 1 < 2309846007304/1000000000000 := by
  rw [wheelAsymptoticB_1_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_1_rounded :
    |wheelAsymptoticB 1-(230985/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_1_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem upsilonDensity_2_decimal_bounds :
    (607927101853/1000000000000 : ℝ) < upsilonDensity 2 ∧ upsilonDensity 2 < 607927101855/1000000000000 := by
  rw [upsilonDensity_2_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_2_rounded :
    |upsilonDensity 2-(607927/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_2_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_2_decimal_bounds :
    (1478301444674/1000000000000 : ℝ) < wheelAsymptoticB 2 ∧ wheelAsymptoticB 2 < 1478301444675/1000000000000 := by
  rw [wheelAsymptoticB_2_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_2_rounded :
    |wheelAsymptoticB 2-(147830/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_2_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem upsilonDensity_6_decimal_bounds :
    (364756261112/1000000000000 : ℝ) < upsilonDensity 6 ∧ upsilonDensity 6 < 364756261113/1000000000000 := by
  rw [upsilonDensity_6_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_6_rounded :
    |upsilonDensity 6-(364756/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_6_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_6_decimal_bounds :
    (1596565560248/1000000000000 : ℝ) < wheelAsymptoticB 6 ∧ wheelAsymptoticB 6 < 1596565560249/1000000000000 := by
  rw [wheelAsymptoticB_6_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_6_rounded :
    |wheelAsymptoticB 6-(159657/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_6_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem upsilonDensity_30_decimal_bounds :
    (280581739317/1000000000000 : ℝ) < upsilonDensity 30 ∧ upsilonDensity 30 < 280581739318/1000000000000 := by
  rw [upsilonDensity_30_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_30_rounded :
    |upsilonDensity 30-(280582/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_30_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_30_decimal_bounds :
    (2066560451505/1000000000000 : ℝ) < wheelAsymptoticB 30 ∧ wheelAsymptoticB 30 < 2066560451506/1000000000000 := by
  rw [wheelAsymptoticB_30_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_30_rounded :
    |wheelAsymptoticB 30-(206656/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_30_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem upsilonDensity_210_decimal_bounds :
    (235688661026/1000000000000 : ℝ) < upsilonDensity 210 ∧ upsilonDensity 210 < 235688661027/1000000000000 := by
  rw [upsilonDensity_210_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_210_rounded :
    |upsilonDensity 210-(235689/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_210_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_210_decimal_bounds :
    (3220114495535/1000000000000 : ℝ) < wheelAsymptoticB 210 ∧ wheelAsymptoticB 210 < 3220114495536/1000000000000 := by
  rw [wheelAsymptoticB_210_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_210_rounded :
    |wheelAsymptoticB 210-(322011/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_210_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem upsilonDensity_2310_decimal_bounds :
    (212506169777/1000000000000 : ℝ) < upsilonDensity 2310 ∧ upsilonDensity 2310 < 212506169778/1000000000000 := by
  rw [upsilonDensity_2310_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_2310_rounded :
    |upsilonDensity 2310-(212506/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_2310_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_2310_decimal_bounds :
    (5270181506481/1000000000000 : ℝ) < wheelAsymptoticB 2310 ∧ wheelAsymptoticB 2310 < 5270181506482/1000000000000 := by
  rw [wheelAsymptoticB_2310_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_2310_rounded :
    |wheelAsymptoticB 2310-(527018/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_2310_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem upsilonDensity_30030_decimal_bounds :
    (195005661678/1000000000000 : ℝ) < upsilonDensity 30030 ∧ upsilonDensity 30030 < 195005661679/1000000000000 := by
  rw [upsilonDensity_30030_exact_pi]
  exact pi_ratio_enclosure pi_square_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem upsilonDensity_30030_rounded :
    |upsilonDensity 30030-(195006/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_30030_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

theorem wheelAsymptoticB_30030_decimal_bounds :
    (7333422880416/1000000000000 : ℝ) < wheelAsymptoticB 30030 ∧ wheelAsymptoticB 30030 < 7333422880417/1000000000000 := by
  rw [wheelAsymptoticB_30030_exact_pi]
  exact pi_ratio_enclosure pi_fourth_twelve_decimal_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wheelAsymptoticB_30030_rounded :
    |wheelAsymptoticB 30030-(733342/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_30030_decimal_bounds
  rw [abs_lt]
  constructor <;> linarith

/-- The old printed wheel-30030 density is outside its rounding cell. -/
theorem upsilonDensity_30030_printed_rounding_false :
    ¬ |upsilonDensity 30030-(195011/1000000 : ℝ)| < 1/2000000 := by
  have h := upsilonDensity_30030_decimal_bounds
  rw [abs_lt]
  intro hf
  linarith

/-- The old printed wheel-30030 B value is outside its rounding cell. -/
theorem wheelAsymptoticB_30030_printed_rounding_false :
    ¬ |wheelAsymptoticB 30030-(733340/100000 : ℝ)| < 1/200000 := by
  have h := wheelAsymptoticB_30030_decimal_bounds
  rw [abs_lt]
  intro hf
  linarith

end BrunTitchmarsh
