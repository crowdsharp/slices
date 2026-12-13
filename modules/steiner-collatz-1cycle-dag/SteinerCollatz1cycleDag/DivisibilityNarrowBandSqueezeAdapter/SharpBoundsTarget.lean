import SteinerCollatz1cycleDag.Specs

open scoped Classical

namespace SteinerCollatz1cycleDag.DivisibilityNarrowBandSqueezeAdapter


theorem div_narrow_band_collatz_ok : SteinerCollatz1cycleDag.Specs.DivisibilityNarrowBandSqueezeAdapterSpec := by
  intro k m hk hm hbig hdiv
  have hgrow : (2 : ℕ)^k < 3^k := Nat.pow_lt_pow_left (by decide) (by omega)
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hgrow) hdiv
  constructor
  · omega
  · intro h1
    subst k
    by_contra hne
    have h8 : (2 : ℕ)^3 ≤ 2^(1+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h10 := hd
    change 8 ≤ 2^(1+m) at h8
    change 2^(1+m) - 3 ≤ 1 at h10
    omega

end SteinerCollatz1cycleDag.DivisibilityNarrowBandSqueezeAdapter
