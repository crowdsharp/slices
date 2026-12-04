import BrunTitchmarsh.PrimeTailEnclosure47
import BrunTitchmarsh.EulerGamma47
import BrunTitchmarsh.PrimeLogPrefix47_3001999
import BrunTitchmarsh.WideLogSound47
import BrunTitchmarsh.WheelAsymptoticParameters
import Mathlib.Data.Real.Pi.Bounds
import BrunTitchmarsh.PrecisionLogCertificates

namespace BrunTitchmarsh
open JacobsthalFormal
set_option Elab.async false
set_option maxHeartbeats 0
attribute [local irreducible] primePowerCorrection

private theorem table4_base_arithmetic47 {g p t e : ℝ}
    (hg : (577215664901523/1000000000000000 : ℝ) < g ∧ g < 577215664901538/1000000000000000)
    (hp : (755366277778987574/1000000000000000000 : ℝ) ≤ p ∧ p ≤ 755366277779204590/1000000000000000000)
    (ht : (2404/10000000000 : ℝ) < t-p ∧ t-p < 58382/100000000000)
    (he : e=g+t) : (1332582183080/1000000000000 : ℝ) < e ∧ e < 1332582526501/1000000000000 := by
  constructor <;> linarith [hg.1,hg.2,hp.1,hp.2,ht.1,ht.2]

theorem selbergEta_bounds47_1 : (1332582183080/1000000000000 : ℝ) < selbergEta 1 ∧ selbergEta 1 < 1332582526501/1000000000000 := by
  have hg := euler_gamma_bounds47
  have hp := primeLogPrefixBounds47_3001999
  have ht := prime_log_tail_enclosure47_3001999
  have he : selbergEta 1 = Real.eulerMascheroniConstant+
      ∑' p : Nat.Primes, Real.log (p : ℕ)/((p : ℝ)*((p : ℝ)-1)) := by simp [selbergEta]
  exact table4_base_arithmetic47 hg hp ht he

end BrunTitchmarsh
