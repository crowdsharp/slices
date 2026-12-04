import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Exact arithmetic from the revised manuscript (November 13, 2026), pp. 12--13,
and verify_oppermann_p3.py. These are arithmetic theorems, not proofs of the
transcendental enclosures or the analytic inequalities using these constants.
The integer-power certificates and rational arithmetic are kernel checked.
-/
namespace Oppermann.Window1

def N₀ : ℕ := 32 * 10^32

theorem sqrt_floor_certificate : (5 * 10^16 : ℕ)^2 < N₀ := by norm_num [N₀]
theorem z_floor_certificate : (7098501 : ℕ)^87 < 10^261 * N₀^10 := by norm_num [N₀]
theorem y_power_certificate : (10 : ℕ)^351 < 969^39 * N₀^7 := by norm_num [N₀]
theorem remainder_power_certificate : (10 : ℕ)^1305 < 991038^145 * N₀^13 := by
  norm_num [N₀]
theorem inverse_sqrt_certificate : (10 : ℕ)^4060 < 2^290 * N₀^119 := by
  norm_num [N₀]
theorem alpha_power_certificate : (10 : ℕ)^1125 < 7172498^125 * N₀^8 := by
  norm_num [N₀]
theorem dy_exponent_certificate : (563/4875 : ℚ) - 10/87 = 77/141375 ∧
    (0 : ℚ) < 77/141375 := by norm_num

def k1 : ℚ := 87/10
def k2 : ℚ := 78/25
def s : ℚ := 357/100
def alpha : ℚ := 8/125
def eps : ℚ := 113/100000
def lam : ℚ := 4-k2
def ka : ℚ := k1*(1/2-alpha-1/k2)
def logNLo : ℚ := 77148458/10^6
def logNHi : ℚ := 77148459/10^6
def logZLo : ℚ := 8867638/10^6
def zLo : ℚ := 7098501/1000
def gammaExpHi : ℚ := 561460/10^6
def logSLo : ℚ := 943905/10^6
def exp2SHi : ℚ := 208046/10^6
def logRatioHi : ℚ := 1025491/10^6
def logInnerHi : ℚ := -(1022460/10^6)
def rhoHi : ℚ := 1+4/10^17
def logRhoNHi : ℚ := logNHi+4/10^17
def yPowerHi : ℚ := 969/10^9
def dPowerHi : ℚ := 991038/10^9
def alphaPowerHi : ℚ := 7172498/10^9
def areaLo : ℚ := 1-2/10^17
def mertLo : ℚ := 1-1/(2*logZLo^2)
def mertHi : ℚ := 1+1/(2*logZLo^2)
def fScaledLo : ℚ := (2*logSLo-3*gammaExpHi*eps*116*exp2SHi)/s
def lowerMainLo : ℚ := (lam/3)*k1*areaLo*mertLo*fScaledLo
def lowerRemainderHi : ℚ :=
  (lam/3)*(1215855/10^6+1/10^7)*rhoHi*dPowerHi*logRhoNHi
def squareHi : ℚ := (lam/3)*(222/100*k1/zLo+
  k2*rhoHi*yPowerHi*(1+3*k2/(2*logNLo)))
def wHi : ℚ := logRatioHi-1+k2/k1+5*k1^3/logNLo^3*(1-k2/k1)
def integralHi : ℚ :=
  2/(1-2*alpha)*(2*logRatioHi+(k2*(1-2*alpha)-2)*logInnerHi)
def vanlalngaiaHi : ℚ :=
  10*k1^3/((1/2-alpha-1/k1)*logNLo^3)*(1-k2/k1)
def m1Hi : ℚ :=
  (1/3)*mertHi*(integralHi+vanlalngaiaHi+k1*gammaExpHi*eps*115*wHi)
def m2Hi : ℚ :=
  (1/3)*mertHi*rhoHi*yPowerHi*(1-k2/k1)*(2*k1/ka+k1*gammaExpHi*eps*115)
def eHi : ℚ := (2/3)*rhoHi*alphaPowerHi*logRhoNHi*wHi

theorem logZ_derived_bound : logZLo < (10/87)*logNLo := by
  norm_num [logZLo, logNLo]

theorem monotonicity_hypotheses :
    (1/2-s/k1)*logNLo > 1 ∧ (1/2-1/k2)*logNLo > 1 ∧
    alpha*logNLo > 1 ∧ 0 < alpha ∧ alpha ≤ 1/2 := by
  norm_num [s, k1, k2, alpha, logNLo]

theorem lower_main_bound : (1.30828550 : ℚ) < lowerMainLo := by
  norm_num [lowerMainLo, lam, k1, k2, areaLo, mertLo, logZLo,
    fScaledLo, logSLo, gammaExpHi, eps, exp2SHi, s]

theorem lower_remainder_bound : lowerRemainderHi < (0.027269 : ℚ) := by
  norm_num [lowerRemainderHi, lam, k2, rhoHi, dPowerHi, logRhoNHi, logNHi]

theorem square_loss_bound : squareHi < (0.00080000 : ℚ) := by
  norm_num [squareHi, lam, k2, k1, zLo, rhoHi, yPowerHi, logNLo]

theorem w_bound : wHi < (0.38871067 : ℚ) := by
  norm_num [wHi, logRatioHi, k1, k2, logNLo]

theorem integral_bound : integralHi < (3.01412025 : ℚ) := by
  norm_num [integralHi, alpha, logRatioHi, k2, logInnerHi]

theorem vanlalngaia_bound : vanlalngaiaHi < (0.02864892 : ℚ) := by
  norm_num [vanlalngaiaHi, k1, alpha, logNLo, k2]

theorem m1_bound : m1Hi < (1.10347540 : ℚ) := by
  norm_num [m1Hi, mertHi, logZLo, integralHi, vanlalngaiaHi, wHi,
    alpha, logRatioHi, logInnerHi, k1, k2, logNLo, gammaExpHi, eps]

theorem m2_bound : m2Hi < (0.00000375 : ℚ) := by
  norm_num [m2Hi, mertHi, logZLo, rhoHi, yPowerHi, k1, k2, ka,
    alpha, gammaExpHi, eps]

theorem e_bound : eHi < (0.14339500 : ℚ) := by
  norm_num [eHi, rhoHi, alphaPowerHi, logRhoNHi, logNHi, wHi,
    logRatioHi, k1, k2, logNLo]

theorem total_rational_margin :
    (1/30 : ℚ) < lowerMainLo - lowerRemainderHi - m1Hi - m2Hi - eHi - squareHi := by
  have h₁ := lower_main_bound
  have h₂ := lower_remainder_bound
  have h₃ := m1_bound
  have h₄ := m2_bound
  have h₅ := e_bound
  have h₆ := square_loss_bound
  linarith

end Oppermann.Window1
