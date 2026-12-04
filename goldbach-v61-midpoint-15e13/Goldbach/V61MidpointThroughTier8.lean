import Goldbach.V61MidpointThroughTier7
import Goldbach.V61MidpointTier8

namespace Goldbach

set_option maxHeartbeats 6000000 in
private theorem primes_below_239 (p : ℕ) (hp : p.Prime)
    (hlt : p < 239) : p ∣ 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

/-- The first eight v61 midpoint tiers, with the strict midpoint window. -/
theorem midpoint_P2_P2_le_13651916 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 13651916) :
    BoundedMidpoint n 1452 := by
  by_cases h : n ≤ 3307946
  · exact (midpoint_P2_P2_le_3307946 he hlo h).mono (by decide)
  · have hn2 : 2 ∣ n := even_iff_two_dvd.mp he
    exact midpoint_of_covered MidpointPacked.tier8 (q := 239) (by decide) (by decide)
      primes_below_239 he (by omega) (by omega) (by omega)

end Goldbach
