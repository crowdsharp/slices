import Oppermann.Window1Powers

namespace Oppermann.BackupWindow

def N₀ : ℕ := 135*10^31

def k1 : ℚ := 43/5
def k2 : ℚ := 157/50
def s : ℚ := 351/100
def alpha : ℚ := 13/200
def eps : ℚ := 113/100000
def lam : ℚ := 4-k2
def ka : ℚ := k1*(1/2-alpha-1/k2)
def logNLo : ℚ := 7628541265/10^8
def logNHi : ℚ := 7628541267/10^8
def logZLo : ℚ := 8870396/10^6
def zLo : ℚ := 7118105/1000
def gammaExpHi : ℚ := 561460/10^6
def logSLo : ℚ := 920282753/10^9
def exp2SHi : ℚ := 220909978/10^9
def logRatioHi : ℚ := 1007539404/10^9
def logInnerHi : ℚ := -(1006178620/10^9)
def rhoHi : ℚ := 1+7/10^17
def logRhoNHi : ℚ := logNHi+7/10^17
def yPowerHi : ℚ := 968043394/10^15
def dPowerHi : ℚ := 904965725/10^12
def alphaPowerHi : ℚ := 7023091151/10^12
def areaLo : ℚ := 1-4/10^17
def mertLo : ℚ := 1-1/(2*logZLo^2)
def mertHi : ℚ := 1+1/(2*logZLo^2)
def fScaledLo : ℚ := (2*logSLo-3*gammaExpHi*eps*116*exp2SHi)/s
def lowerMainLo : ℚ := (lam/3)*k1*areaLo*mertLo*fScaledLo
def lowerRemainderHi : ℚ :=
  (lam/3)*(1215855/10^6+1/10^6)*rhoHi*dPowerHi*logRhoNHi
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


set_option exponentiation.threshold 5000
set_option maxRecDepth 5000

theorem sqrt_floor_certificate : (3*10^16 : ℕ)^2 < N₀ := by norm_num [N₀]
theorem z_floor_certificate : (7118105 : ℕ)^43 < 1000^43*N₀^5 := by norm_num [N₀]
theorem y_power_certificate : (10^15 : ℕ)^314 < 968043394^314*N₀^57 := by norm_num [N₀]
theorem remainder_power_certificate : (10^12 : ℕ)^860 < 904965725^860*N₀^79 := by norm_num [N₀]
theorem alpha_power_certificate : (10^12 : ℕ)^200 < 7023091151^200*N₀^13 := by norm_num [N₀]
theorem inverse_sqrt_certificate : (10^12 : ℕ)^860 < 2^860*N₀^351 := by norm_num [N₀]

theorem lower_main_bound : (7815691/6250000 : ℚ) < lowerMainLo := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem lower_remainder_bound : lowerRemainderHi < (2406207/100000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem m1_bound : m1Hi < (21501747/20000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem m2_bound : m2Hi < (367/100000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

theorem e_bound : eHi < (13472701/100000000 : ℚ) := by
  norm_num [k1, k2, s, alpha, eps, logNLo, logNHi, logZLo, zLo, gammaExpHi, logSLo, exp2SHi, logRatioHi, logInnerHi, rhoHi, yPowerHi, dPowerHi, alphaPowerHi, areaLo, logRhoNHi, lam, ka, mertLo, mertHi, fScaledLo, lowerMainLo, lowerRemainderHi, wHi, integralHi, vanlalngaiaHi, m1Hi, m2Hi, eHi]

end Oppermann.BackupWindow
