import Goldbach.V61MidpointIntegration
import Goldbach.V61MidpointTier4
import Goldbach.V61MidpointTier5

namespace Goldbach

private theorem primes_below_twenty_three (p : ℕ) (hp : p.Prime) (hlt : p < 23) :
    p ∣ 9699690 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

private theorem primes_below_forty_three (p : ℕ) (hp : p.Prime) (hlt : p < 43) :
    p ∣ 304250263527210 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

/-- V61's first four midpoint tiers, including the strict window bound at each input. -/
theorem midpoint_P2_P2_le_12164 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 12164) :
    BoundedMidpoint n 210 := by
  by_cases h : n ≤ 2194
  · obtain ⟨a, b, horder, ha, hb, hgood, hrough, haP₂, hbP₂, hcount, hab, hpow⟩ :=
      midpoint_P2_P2_le_2194 he hlo h
    have hbound : (if n ≤ 340 then if n ≤ 122 then 24 else 48 else 108) ≤ 210 := by
      split_ifs <;> omega
    exact ⟨a, b, horder, ha, hb, hgood, hrough, haP₂, hbP₂, hcount, hab.trans hbound, hpow⟩
  · have hn2 : 2 ∣ n := even_iff_two_dvd.mp he
    exact midpoint_of_covered MidpointPacked.tier4 (q := 23) (by decide) (by decide)
      primes_below_twenty_three he (by omega) (by omega) (by omega)

/-- V61's first five midpoint tiers, including the strict window bound at each input. -/
theorem midpoint_P2_P2_le_79504 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 79504) :
    BoundedMidpoint n 420 := by
  by_cases h : n ≤ 12164
  · exact (midpoint_P2_P2_le_12164 he hlo h).mono (by decide)
  · have hn2 : 2 ∣ n := even_iff_two_dvd.mp he
    exact midpoint_of_covered MidpointPacked.tier5 (q := 43) (by decide) (by decide)
      primes_below_forty_three he (by omega) (by omega) (by omega)

end Goldbach
