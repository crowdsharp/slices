import Goldbach.V61MidpointThroughTier5
import Goldbach.V61MidpointTier6

namespace Goldbach

private theorem primes_below_seventy_nine (p : ℕ) (hp : p.Prime) (hlt : p < 79) :
    p ∣ 40729680599249024150621323470 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

/-- V61's first six midpoint tiers, with the exact strict midpoint window. -/
theorem midpoint_P2_P2_le_493036 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 493036) :
    BoundedMidpoint n 744 := by
  by_cases h : n ≤ 79504
  · exact (midpoint_P2_P2_le_79504 he hlo h).mono (by decide)
  · have hn2 : 2 ∣ n := even_iff_two_dvd.mp he
    exact midpoint_of_covered MidpointPacked.tier6 (q := 79) (by decide) (by decide)
      primes_below_seventy_nine he (by omega) (by omega) (by omega)

end Goldbach
