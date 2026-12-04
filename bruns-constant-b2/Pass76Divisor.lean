import Pass76Small
import TwinBrunSieve.DivisorLargeEstimates
import TwinBrunSieve.DivisorMiddleData

namespace TwinBrunSieve.Certificate76
set_option maxHeartbeats 2000000

/-- A fifth-power comparison converts the inverse-split bound to x^(-2/5). -/
theorem hyperbola_twoFifths_upper {m x : ℝ} (hm : 8 ≤ m) (hx : 0 ≤ x)
    (hhi : x ≤ (m+1)^2) : x^(2/5 : ℝ) ≤ 3*m/4 := by
  have hm0 : 0 ≤ m := by linarith
  have hsucc : m+1 ≤ 9*m/8 := by linarith
  have h1 : x^2 ≤ (m+1)^4 := by
    have h := pow_le_pow_left₀ hx hhi 2
    nlinarith only [h]
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ m+1) hsucc 4
  have h3 : (9*m/8)^4 ≤ (3*m/4)^5 := by
    have h := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 4)
    nlinarith [pow_nonneg hm0 4]
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
  rw [twoFifths_pow_five hx]
  exact h1.trans (h2.trans h3)

theorem inverse_split_power_budget {m : ℝ} (hm : 8 ≤ m) :
    (m⁻¹+(m⁻¹)^2)*(3*m/4) ≤ 1 := by
  have hm0 : 0 < m := by linarith
  have ht : m⁻¹ ≤ 1/8 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<8) hm
  have he : (m⁻¹+(m⁻¹)^2)*(3*m/4) = 3/4+(3/4)*m⁻¹ := by
    field_simp
    <;> ring
  rw [he]
  linarith

/-- The actual divisor-error bound is unconditional on the full large range. -/
theorem actual_divisor_error_ge_sixty_four {x : ℝ} (hx64 : 64 ≤ x) :
    |divisorLogError (2*Real.eulerMascheroniConstant) divisorStieltjesConstant x| ≤
      x^(-(2/5 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  let M := Nat.sqrt ⌊x⌋₊
  have hM : 8 ≤ M := by
    apply Nat.le_sqrt.mpr
    exact (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx64)
  have hlo : M*M ≤ ⌊x⌋₊ := Nat.sqrt_le _
  have hhi : ⌊x⌋₊ < (M+1)*(M+1) := Nat.lt_succ_sqrt _
  have hhiR : x ≤ ((M : ℝ)+1)^2 := by
    have h := (Nat.floor_lt hx0.le).mp hhi
    push_cast at h
    nlinarith
  have hmR : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have herr := divisor_error_large_split hM hx0 hlo hhi
  have hp := hyperbola_twoFifths_upper hmR hx0.le hhiR
  have hb := inverse_split_power_budget hmR
  have he : 0 ≤ (M : ℝ)⁻¹+((M : ℝ)⁻¹)^2 := by positivity
  simpa only [one_mul,divisorStieltjesConstant] using
    divisor_error_power_transfer (C:=1) hx0 he herr hp hb

set_option maxHeartbeats 1500000

/-- Every integer cell from 8 through 63 has the stronger constant 0.7. -/
theorem actual_divisor_error_middle_cell {N : ℕ} {x : ℝ}
    (hN : 8 ≤ N ∧ N ≤ 63) (hxL : (N : ℝ) ≤ x) (hxU : x < (N : ℝ)+1) :
    |divisorLogError (2*Real.eulerMascheroniConstant) divisorStieltjesConstant x| ≤
      (7/10)*x^(-(2/5 : ℝ)) := by
  obtain ⟨hl0,he,hq,heL,heU,hroot,hbudget⟩ := divisorMiddle_rational_checks hN
  have hl := (stieltjesLog_certified (n:=N) ⟨by omega,by omega⟩).1
  have hu := (stieltjesLog_certified (n:=N+1) ⟨by omega,by omega⟩).2
  have hb : (11544313/10^7 : ℝ) ≤ 2*Real.eulerMascheroniConstant ∧
      2*Real.eulerMascheroniConstant ≤ 115443136/10^8 := by
    have h := euler_gamma_enclosure
    constructor <;> linarith
  have hc := divisorStieltjesConstant_numeric
  convert divisorLogError_rational_cell (b:=2*Real.eulerMascheroniConstant)
    (c:=divisorStieltjesConstant) (bL:=11544313/10^7) (bU:=115443136/10^8)
    (cL:=239/500) (cU:=47881/10^5) (l:=stieltjesLogLower N)
    (u:=stieltjesLogUpper (N+1)) (e:=divisorMiddleErrorBudget N)
    (q:=divisorMiddlePowerUpper N) (C:=7/10) (by omega) hxL hxU
    (by norm_num) (by norm_num at hb ⊢; exact hb) (by norm_num at hc ⊢; exact hc) hl0 hl
    (by simpa using hu) he hq heL heU hroot hbudget using 1 <;> norm_num

/-- The actual error is bounded uniformly on the complete remaining finite range. -/
theorem actual_divisor_error_middle_070 {x : ℝ} (hx8 : 8 ≤ x) (hx64 : x < 64) :
    |divisorLogError (2*Real.eulerMascheroniConstant) divisorStieltjesConstant x| ≤
      (7/10)*x^(-(2/5 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have hL : 8 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx8)
  have hU : ⌊x⌋₊ < 64 := (Nat.floor_lt hx0).mpr (by simpa using hx64)
  exact actual_divisor_error_middle_cell ⟨hL,by omega⟩ (Nat.floor_le hx0)
    (Nat.lt_floor_add_one x)

open Filter Topology

/-- The large and middle ranges together have constant one. -/
theorem actual_divisor_error_ge_eight {x : ℝ} (hx : 8 ≤ x) :
    |divisorLogError (2*Real.eulerMascheroniConstant) divisorStieltjesConstant x| ≤
      x^(-(2/5 : ℝ)) := by
  by_cases h64 : x < 64
  · apply (actual_divisor_error_middle_070 hx h64).trans
    have hp := Real.rpow_nonneg (by linarith : 0 ≤ x) (-(2/5 : ℝ))
    linarith
  · exact actual_divisor_error_ge_sixty_four (by linarith)

/-- The actual divisor error with the standard constants, for every x>0. -/
theorem actual_divisor_error_all_positive {x : ℝ} (hx : 0 < x) :
    |divisorLogError (2*Real.eulerMascheroniConstant) divisorStieltjesConstant x| ≤
      (10503/10000)*x^(-(2/5 : ℝ)) := by
  by_cases h8 : x < 8
  · exact actual_divisor_error_below_eight hx h8
  · apply (actual_divisor_error_ge_eight (by linarith : 8 ≤ x)).trans
    have hp := Real.rpow_nonneg hx.le (-(2/5 : ℝ))
    linarith
end TwinBrunSieve.Certificate76
