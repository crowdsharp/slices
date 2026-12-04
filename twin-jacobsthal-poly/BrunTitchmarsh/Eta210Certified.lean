import BrunTitchmarsh.EtaPrimeCertificate
import BrunTitchmarsh.EulerGammaCertificate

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

theorem selbergEta_210_lower_rational : (2644663962305 / 1000000000000 : ℝ) ≤
    selbergEta 210 := by
  have hg := eulerGamma_lower
  have hp := prime_log_sum_lower
  have hw := wheelLogFloor_sum_sound 210
  rw [wheelLogFloor_210] at hw
  norm_num only [Nat.cast_ofNat] at hw
  unfold selbergEta
  linarith

/-- A convenient five-decimal lower bound; no numerical oracle or prime-tail input. -/
theorem selbergEta_210_lower : (132233 / 50000 : ℝ) ≤ selbergEta 210 :=
  (by norm_num : (132233 / 50000 : ℝ) ≤ 2644663962305 / 1000000000000).trans
    selbergEta_210_lower_rational

theorem selbergEta_lcm_210_lower {k : ℕ} (hk : 0 < k) :
    (132233 / 50000 : ℝ) ≤ selbergEta (Nat.lcm k 210) :=
  selbergEta_210_lower.trans (selbergEta_lcm_210 hk)

theorem jSum_210_explicit_lower {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * (Real.log X + 132233 / 50000) - (87 / 20 : ℝ) / Real.sqrt X ≤
      jSum 210 X := by
  have h := jSum_210_eta_lower hX
  have he := selbergEta_210_lower
  linarith

theorem jSum_210_normalized_lower {X : ℝ} (hX : 1 ≤ X) :
    Real.log X + 132233 / 50000 - (609 / 32 : ℝ) / Real.sqrt X ≤ (35 / 8 : ℝ) * jSum 210 X := by
  have h := jSum_210_explicit_lower hX
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end BrunTitchmarsh
