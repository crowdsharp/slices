import Pass83Divisors
import Pass80Factors
import Mathlib.Data.Nat.Prime.Factorial

namespace TwinBrunSieve.Certificate83

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem product_divides : trialProduct ∣ Nat.factorial 3115 := by decide +kernel

theorem primeFlag_iff {p : ℕ} (hp : p ≤ 9699692) : primeFlag p = true ↔ p.Prime := by
  unfold primeFlag
  split
  · exact Certificate80.primeCheck_iff (by omega)
  · rename_i hbig
    rw [decide_eq_true_eq]
    constructor
    · intro hc
      by_contra h
      let d := p.minFac
      have hd : d.Prime := Nat.minFac_prime (by omega)
      have hs := Nat.minFac_sq_le_self (by omega : 0<p) h
      have hb : d < 3116 := by
        by_contra hn
        have h₂ := Nat.mul_self_le_mul_self (show 3116 ≤ d by omega)
        dsimp [d] at h₂
        rw [pow_two] at hs
        omega
      have ht := small_divides ⟨d,hb⟩ ((Certificate80.primeCheck_iff (by omega : d≤300002)).mpr hd)
      have hg := Nat.dvd_gcd (Nat.minFac_dvd p) ht
      rw [show Nat.gcd p trialProduct=1 from hc] at hg
      exact hd.ne_one (Nat.eq_one_of_dvd_one hg)
    · intro h
      apply h.coprime_iff_not_dvd.mpr
      intro hd
      exact hbig (h.dvd_factorial.mp (dvd_trans hd product_divides))

end TwinBrunSieve.Certificate83
