import TwinBrunSieve.DivisorErrorCells
import TwinBrunSieve.SmallPrimeLogs
import TwinBrunSieve.GammaEnclosure

/-! The finite 1 ≤ x < 8 part of the divisor-error proof. The constant
coefficient box is explicit and is not a certificate for the first
Stieltjes constant. -/
namespace TwinBrunSieve
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def divisorCellLogLower (N : ℕ) : ℚ :=
  match N with
  | 2 => 693147/10^6
  | 3 => 1098612/10^6
  | 4 => 1386294/10^6
  | 5 => 1609437/10^6
  | 6 => 1791759/10^6
  | 7 => 1945910/10^6
  | 8 => 2079441/10^6
  | _ => 0

def divisorCellLogUpper (N : ℕ) : ℚ :=
  match N with
  | 2 => 693148/10^6
  | 3 => 1098613/10^6
  | 4 => 1386296/10^6
  | 5 => 1609438/10^6
  | 6 => 1791761/10^6
  | 7 => 1945911/10^6
  | 8 => 2079444/10^6
  | _ => 0

theorem divisorCellLog_certified {N : ℕ} (hN : 1 ≤ N ∧ N ≤ 8) :
    (divisorCellLogLower N : ℝ) ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ (divisorCellLogUpper N : ℝ) := by
  have h2 := log_2_six_decimal
  have h3 := log_3_six_decimal
  have h5 := log_5_six_decimal
  have h7 := log_7_six_decimal
  have h4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have h6 : Real.log (6 : ℝ) = Real.log 2+Real.log 3 := by
    rw [show (6 : ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h8 : Real.log (8 : ℝ) = 3*Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num,Real.log_pow]; norm_num
  rcases hN with ⟨hN1,hN8⟩
  interval_cases N <;> norm_num [divisorCellLogLower,divisorCellLogUpper] at *
  all_goals constructor <;> linarith

def divisorCellErrorBudget (N : ℕ) : ℚ := if N ≤ 2 then 11/20 else 2/5

def divisorCellPowerUpper (N : ℕ) : ℚ :=
  match N with
  | 1 => 4/3
  | 2 => 8/5
  | 3 => 7/4
  | 4 => 2
  | 5 => 21/10
  | 6 => 11/5
  | 7 => 23/10
  | _ => 0

/-- Exact rational table check, including the divisor counts and sums. -/
theorem divisorCell_rational_checks {N : ℕ} (hN : 1 ≤ N ∧ N ≤ 7) :
    0 ≤ divisorCellLogLower N ∧
    0 ≤ divisorCellErrorBudget N ∧ 0 ≤ divisorCellPowerUpper N ∧
    divisorWeightedPartial N-
      ((divisorCellLogLower N)^2/2+(577/500)*divisorCellLogLower N+47/100)
        ≤ divisorCellErrorBudget N ∧
    ((divisorCellLogUpper (N+1))^2/2+(231/200)*divisorCellLogUpper (N+1)+49/100)-
      divisorWeightedPartial N ≤ divisorCellErrorBudget N ∧
    ((N+1 : ℕ) : ℚ)^2 ≤ (divisorCellPowerUpper N)^5 ∧
    divisorCellErrorBudget N*divisorCellPowerUpper N ≤ 23/25 := by
  have hd1 : (1 : ℕ).divisors.card = 1 := by decide
  have hd2 : (2 : ℕ).divisors.card = 2 := by decide
  have hd3 : (3 : ℕ).divisors.card = 2 := by decide
  have hd4 : (4 : ℕ).divisors.card = 3 := by decide
  have hd5 : (5 : ℕ).divisors.card = 2 := by decide
  have hd6 : (6 : ℕ).divisors.card = 4 := by decide
  have hd7 : (7 : ℕ).divisors.card = 2 := by decide
  rcases hN with ⟨hN1,hN7⟩
  interval_cases N <;> norm_num [divisorCellLogLower,divisorCellLogUpper,
    divisorCellErrorBudget,divisorCellPowerUpper,divisorWeightedPartial,
    Finset.sum_Icc_succ_top,hd1,hd2,hd3,hd4,hd5,hd6,hd7]

/-- A single certified cell, with a stronger constant than the all-x target. -/
theorem divisorLogError_cell_092 {N : ℕ} {x b c : ℝ}
    (hN : 1 ≤ N ∧ N ≤ 7) (hxL : (N : ℝ) ≤ x) (hxU : x < (N : ℝ)+1)
    (hb : (577/500 : ℝ) ≤ b ∧ b ≤ 231/200)
    (hc : (47/100 : ℝ) ≤ c ∧ c ≤ 49/100) :
    |divisorLogError b c x| ≤ (23/25)*x^(-(2/5 : ℝ)) := by
  obtain ⟨hl0,he,hq,heL,heU,hroot,hbudget⟩ := divisorCell_rational_checks hN
  have hl := (divisorCellLog_certified ⟨hN.1,by omega⟩).1
  have hu := (divisorCellLog_certified (N:=N+1) ⟨by omega,by omega⟩).2
  convert divisorLogError_rational_cell (b:=b) (c:=c) (bL:=577/500) (bU:=231/200)
    (cL:=47/100) (cU:=49/100) (l:=divisorCellLogLower N)
    (u:=divisorCellLogUpper (N+1)) (e:=divisorCellErrorBudget N)
    (q:=divisorCellPowerUpper N) (C:=23/25) hN.1 hxL hxU
    (by norm_num) (by simpa using hb) (by simpa using hc) hl0 hl
    (by simpa using hu) he hq heL heU hroot hbudget using 1 <;> norm_num

/-- Uniform finite-range estimate for all coefficients in the stated boxes. -/
theorem divisorLogError_finite_range_092 {x b c : ℝ}
    (hxL : 1 ≤ x) (hxU : x < 8)
    (hb : (577/500 : ℝ) ≤ b ∧ b ≤ 231/200)
    (hc : (47/100 : ℝ) ≤ c ∧ c ≤ 49/100) :
    |divisorLogError b c x| ≤ (23/25)*x^(-(2/5 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have hfloorL : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hxL)
  have hfloorU : ⌊x⌋₊ < 8 := (Nat.floor_lt hx0).mpr (by simpa using hxU)
  exact divisorLogError_cell_092 ⟨hfloorL,by omega⟩ (Nat.floor_le hx0)
    (Nat.lt_floor_add_one x) hb hc

/-- Euler's coefficient is discharged using its existing certified enclosure. -/
theorem divisorLogError_euler_finite_range {x c : ℝ}
    (hxL : 1 ≤ x) (hxU : x < 8)
    (hc : (47/100 : ℝ) ≤ c ∧ c ≤ 49/100) :
    |divisorLogError (2*Real.eulerMascheroniConstant) c x| ≤
      (23/25)*x^(-(2/5 : ℝ)) := by
  apply divisorLogError_finite_range_092 hxL hxU _ hc
  have h := euler_gamma_enclosure
  constructor <;> linarith

/-- The middle range of the target 1.0503 estimate is therefore discharged
once the single constant-coefficient enclosure is supplied. -/
theorem divisorLogError_finite_range_target {x c : ℝ}
    (hxL : 1 ≤ x) (hxU : x < 8)
    (hc : (47/100 : ℝ) ≤ c ∧ c ≤ 49/100) :
    |divisorLogError (2*Real.eulerMascheroniConstant) c x| ≤
      (10503/10000)*x^(-(2/5 : ℝ)) := by
  apply (divisorLogError_euler_finite_range hxL hxU hc).trans
  apply mul_le_mul_of_nonneg_right (by norm_num)
  exact Real.rpow_nonneg (by linarith) _

end TwinBrunSieve
