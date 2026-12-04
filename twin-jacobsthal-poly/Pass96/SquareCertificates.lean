import Pass96.Geometry
import Subcubic.RankinEndpointLogs

/-! Rational lower endpoints used to bound the full prime-square loss. -/
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
namespace Subcubic.Pass96
open Pass95

noncomputable def zFloor : Fin 8 → ℝ
  | 0 => 103000
  | 1 => 156000
  | 2 => 277000
  | 3 => 990000
  | 4 => 1000000
  | 5 => 1000000
  | 6 => 10^12
  | 7 => 10^12

noncomputable def rootFloor : Fin 8 → ℝ
  | 0 => 1308239/10000
  | 1 => 16681/100
  | 2 => 612109/2500
  | 3 => 1160397/2500
  | 4 => 1834749/1250
  | 5 => 100000
  | 6 => 10^12
  | 7 => 10^12

noncomputable def decade : Fin 8 → ℕ
  | 0 => 38
  | 1 => 40
  | 2 => 43
  | 3 => 48
  | 4 => 57
  | 5 => 100
  | 6 => 220
  | 7 => 220

noncomputable def logFloor (i : Fin 8) : ℝ := (decade i : ℝ) * (23025/10000)

theorem square_parameter_bounds (i : Fin 8) :
    2 < zFloor i ∧ 0 < rootFloor i ∧ 0 < logFloor i ∧ 0 < siftExponent i := by
  fin_cases i <;> norm_num [zFloor, rootFloor, logFloor, decade, siftExponent]

theorem square_lower_endpoints {v : ℝ} (i : Fin 8) (hi : inWindow i v) :
    zFloor i ≤ v ^ siftExponent i ∧ rootFloor i ≤ v ^ (1/18 : ℝ) ∧ logFloor i ≤ Real.log v := by
  have hdec : (10 : ℝ)^(decade i) ≤ v := by
    fin_cases i <;> first | exact hi.1 | exact le_trans (by norm_num [decade,windowStart]) hi.1 |
      exact le_trans (by norm_num [decade]) hi
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<10^(decade i)) hdec
  rw [Real.log_pow] at hlog
  have hlo : logFloor i ≤ Real.log v := le_trans
    (mul_le_mul_of_nonneg_left (le_trans (by norm_num) rankin_log_ten_bounds.1)
      (Nat.cast_nonneg (decade i))) hlog
  refine ⟨?_, ?_, hlo⟩
  · fin_cases i
    · have hB : (126*10^36 : ℝ) ≤ v := (by norm_num [inWindow, windowStart] at hi ⊢; exact hi.1)
      have h := lt_fractional_power_of_power_lt (u := (126*10^36 : ℝ)) (p := (103000 : ℝ))
        (m := 5) (n := 38) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 0 ≤ (126*10^36 : ℝ)^siftExponent 0).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 0).2.2.2.le)
    · have hB : (10^40 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^40 : ℝ)) (p := (156000 : ℝ))
        (m := 10) (n := 77) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 1 ≤ (10^40 : ℝ)^siftExponent 1).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 1).2.2.2.le)
    · have hB : (10^43 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^43 : ℝ)) (p := (277000 : ℝ))
        (m := 10) (n := 79) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 2 ≤ (10^43 : ℝ)^siftExponent 2).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 2).2.2.2.le)
    · have hB : (10^48 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^48 : ℝ)) (p := (990000 : ℝ))
        (m := 1) (n := 8) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 3 ≤ (10^48 : ℝ)^siftExponent 3).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 3).2.2.2.le)
    · have hB : (10^57 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^57 : ℝ)) (p := (1000000 : ℝ))
        (m := 1) (n := 8) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 4 ≤ (10^57 : ℝ)^siftExponent 4).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 4).2.2.2.le)
    · have hB : (10^100 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^100 : ℝ)) (p := (1000000 : ℝ))
        (m := 10) (n := 81) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 5 ≤ (10^100 : ℝ)^siftExponent 5).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 5).2.2.2.le)
    · have hB : (10^220 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^220 : ℝ)) (p := (10^12 : ℝ))
        (m := 10) (n := 81) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 6 ≤ (10^220 : ℝ)^siftExponent 6).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 6).2.2.2.le)
    · have hB : (10^220 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^220 : ℝ)) (p := (10^12 : ℝ))
        (m := 10) (n := 81) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [zFloor, siftExponent] using h.le : zFloor 7 ≤ (10^220 : ℝ)^siftExponent 7).trans
        (Real.rpow_le_rpow (by norm_num) hB (square_parameter_bounds 7).2.2.2.le)
  · fin_cases i
    · have hB : (126*10^36 : ℝ) ≤ v := (by norm_num [inWindow, windowStart] at hi ⊢; exact hi.1)
      have h := lt_fractional_power_of_power_lt (u := (126*10^36 : ℝ)) (p := (1308239/10000 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 0 ≤ (126*10^36 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^40 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^40 : ℝ)) (p := (16681/100 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 1 ≤ (10^40 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^43 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^43 : ℝ)) (p := (612109/2500 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 2 ≤ (10^43 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^48 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^48 : ℝ)) (p := (1160397/2500 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 3 ≤ (10^48 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^57 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^57 : ℝ)) (p := (1834749/1250 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 4 ≤ (10^57 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^100 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^100 : ℝ)) (p := (100000 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 5 ≤ (10^100 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^220 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^220 : ℝ)) (p := (10^12 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 6 ≤ (10^220 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))
    · have hB : (10^220 : ℝ) ≤ v := hdec
      have h := lt_fractional_power_of_power_lt (u := (10^220 : ℝ)) (p := (10^12 : ℝ))
        (m := 1) (n := 18) (by norm_num) (by norm_num) (by norm_num)
      exact (by simpa [rootFloor] using h.le : rootFloor 7 ≤ (10^220 : ℝ)^(1/18 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hB (by norm_num : (0:ℝ) ≤ 1/18))

/-- The two summands come from reciprocal prime squares and the endpoint prime count. -/
noncomputable def squareCoefficient (i : Fin 8) : ℝ :=
  rho/2 * ((222/100) / (siftExponent i * (zFloor i-2))) +
    (2*rho/((9/4)*rootFloor i)) * (1+3/logFloor i)

theorem square_numeric (i : Fin 8) :
    weight i * squareCoefficient i ≤ 2 * ((windowTerms i).squareLoss : ℝ) := by
  fin_cases i <;> norm_num [weight, squareCoefficient, rho, zFloor, rootFloor, logFloor,
    decade, siftExponent, windowTerms]

theorem improved_net_margin (i : Fin 8) :
    (4862440/100000000 : ℝ) * weight i <
      2 * (((windowTerms i).lowerSieve : ℝ) - ((windowTerms i).remainder : ℝ)
        - ((windowTerms i).upperSelberg : ℝ)) - weight i * squareCoefficient i := by
  fin_cases i <;> norm_num [weight, squareCoefficient, rho, zFloor, rootFloor, logFloor,
    decade, siftExponent, windowTerms]

end Subcubic.Pass96
