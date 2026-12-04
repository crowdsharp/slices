import Goldbach.V61MidpointThroughTier6
import Goldbach.V61MidpointTier7

namespace Goldbach

set_option maxHeartbeats 1500000 in
private theorem primes_below_one_hundred_forty_nine (p : ℕ) (hp : p.Prime)
    (hlt : p < 149) : p ∣ 10014646650599190067509233131649940057366334653200433090 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

/-- V61's first seven midpoint tiers, with the strict midpoint window. -/
theorem midpoint_P2_P2_le_3307946 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 3307946) :
    BoundedMidpoint n 1116 := by
  by_cases h : n ≤ 493036
  · exact (midpoint_P2_P2_le_493036 he hlo h).mono (by decide)
  · have hn2 : 2 ∣ n := even_iff_two_dvd.mp he
    exact midpoint_of_covered MidpointPacked.tier7 (q := 149) (by decide) (by decide)
      primes_below_one_hundred_forty_nine he (by omega) (by omega) (by omega)

end Goldbach
