import BrunTitchmarsh.EtaPrimeCertificate
import BrunTitchmarsh.LogFixedPoint
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Fully numerical eta and J lower bounds, with all witnesses checked in Lean. -/
namespace BrunTitchmarsh
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wheelLogFloor (p : ℕ) : ℕ := logNatLower p (certificateLogExponent p) / p

theorem wheelLogFloor_sound {p : ℕ} (hp : 0 < p) :
    (wheelLogFloor p : ℝ) / 1000000000000 ≤ Real.log p / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hnat := Nat.div_mul_le_self (logNatLower p (certificateLogExponent p)) p
  have hr : (wheelLogFloor p : ℝ) * (p : ℝ) ≤ logNatLower p (certificateLogExponent p) := by
    exact_mod_cast hnat
  calc
    _ ≤ ((logNatLower p (certificateLogExponent p) : ℝ) / 1000000000000) / p := by
      apply (le_div_iff₀ hp0).mpr
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hr (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right (logNatLower_certificate_sound hp) hp0.le

theorem wheelLogFloor_sum_sound (M : ℕ) :
    ((∑ p ∈ M.primeFactors, wheelLogFloor p : ℕ) : ℝ) / 1000000000000 ≤
      ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ) := by
  push_cast
  rw [sum_div]
  exact sum_le_sum (fun p hp => wheelLogFloor_sound (Nat.prime_of_mem_primeFactors hp).pos)

theorem primeFactors_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 * (5 * 7) ≠ 0),
    Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 * 7 ≠ 0),
    Nat.primeFactors_mul (by decide : 5 ≠ 0) (by decide : 7 ≠ 0)]
  rw [(by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
    (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
  decide

theorem wheelLogFloor_210 : ∑ p ∈ Nat.primeFactors 210, wheelLogFloor p = 1312652433134 := by
  rw [primeFactors_210]
  decide

end BrunTitchmarsh
