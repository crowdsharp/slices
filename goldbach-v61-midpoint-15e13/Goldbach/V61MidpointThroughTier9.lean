import Goldbach.V61MidpointThroughTier8
import Goldbach.V61MidpointTier9

namespace Goldbach

set_option maxHeartbeats 6000000 in
private theorem primes_below_347 (p : ℕ) (hp : p.Prime)
    (hlt : p < 347) : p ∣ 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453790 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

/-- The first nine v61 midpoint tiers, with the strict midpoint window. -/
theorem midpoint_P2_P2_le_38950080 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 38950080) :
    BoundedMidpoint n 1908 := by
  by_cases h : n ≤ 13651916
  · exact (midpoint_P2_P2_le_13651916 he hlo h).mono (by decide)
  · have hn2 : 2 ∣ n := even_iff_two_dvd.mp he
    exact midpoint_of_covered MidpointPacked.tier9 (q := 347) (by decide) (by decide)
      primes_below_347 he (by omega) (by omega) (by omega)

end Goldbach
