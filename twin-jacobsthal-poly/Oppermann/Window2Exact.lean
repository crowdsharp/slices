import Oppermann.Window1Powers

namespace Oppermann.Window2

def N₀ : ℕ := 10^42

def k1 : ℚ := 42/5
def k2 : ℚ := 31/10
def s : ℚ := 71/20
def alpha : ℚ := 57/1000
def eps : ℚ := 7/25000
def lam : ℚ := 4-k2
def ka : ℚ := k1*(1/2-alpha-1/k2)
def logNLo : ℚ := 9670857390/10^8
def logNHi : ℚ := 9670857391/10^8
def logZLo : ℚ := 11512925/10^6
def zLo : ℚ := 99999
def gammaExpHi : ℚ := 561460/10^6
def logSLo : ℚ := 936093359/10^9
def exp2SHi : ℚ := 212247974/10^9
def logRatioHi : ℚ := 996829595/10^9
def logInnerHi : ℚ := -(989616258/10^9)
def rhoHi : ℚ := 1+3/10^21
def logRhoNHi : ℚ := logNHi+3/10^21
def yPowerHi : ℚ := 353499/10^13
def dPowerHi : ℚ := 562341326/10^12
def alphaPowerHi : ℚ := 4036453930/10^12
def areaLo : ℚ := 1-2/10^21
def mertLo : ℚ := 1-1/(2*logZLo^2)
def mertHi : ℚ := 1+1/(2*logZLo^2)
def fScaledLo : ℚ := (2*logSLo-3*gammaExpHi*eps*110*exp2SHi)/s
def lowerMainLo : ℚ := (lam/3)*k1*areaLo*mertLo*fScaledLo
def lowerRemainderHi : ℚ :=
  (lam/3)*(1215855/10^6+1/10^8)*rhoHi*dPowerHi*logRhoNHi
def wHi : ℚ := logRatioHi-1+k2/k1+5*k1^3/logNLo^3*(1-k2/k1)
def integralHi : ℚ :=
  2/(1-2*alpha)*(2*logRatioHi+(k2*(1-2*alpha)-2)*logInnerHi)
def vanlalngaiaHi : ℚ :=
  10*k1^3/((1/2-alpha-1/k1)*logNLo^3)*(1-k2/k1)
def m1Hi : ℚ :=
  (1/3)*mertHi*(integralHi+vanlalngaiaHi+k1*gammaExpHi*eps*109*wHi)
def m2Hi : ℚ :=
  (1/3)*mertHi*rhoHi*yPowerHi*(1-k2/k1)*(2*k1/ka+k1*gammaExpHi*eps*109)
def eHi : ℚ := (2/3)*rhoHi*alphaPowerHi*logRhoNHi*wHi


set_option exponentiation.threshold 5000
set_option maxRecDepth 5000

theorem sqrt_floor_certificate : (9*10^20 : ℕ)^2 < N₀ := by norm_num [N₀]
theorem y_power_certificate : (10^13 : ℕ)^62 < 353499^62*N₀^11 := by norm_num [N₀]
theorem remainder_power_certificate : (10^12 : ℕ)^168 < 562341326^168*N₀^13 := by norm_num [N₀]
theorem alpha_power_certificate : (10^12 : ℕ)^1000 < 4036453930^1000*N₀^57 := by norm_num [N₀]
theorem inverse_sqrt_certificate : (10^16 : ℕ)^168 < 2^168*N₀^71 := by norm_num [N₀]

theorem lower_main_bound : (131618871/100000000 : ℚ) < lowerMainLo := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem lower_remainder_bound : lowerRemainderHi < (123979/6250000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem m1_bound : m1Hi < (96973007/100000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem m2_bound : m2Hi < (13/100000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem e_bound : eHi < (4787691/50000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

end Oppermann.Window2
