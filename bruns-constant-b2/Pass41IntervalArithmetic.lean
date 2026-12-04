import Pass40NumericalBridge

namespace TwinBrunSieve.Certificate41

/-- A linear function on an interval is bounded by its endpoint bounds. -/
theorem mul_upper_endpoints {a b x c U : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hA : a*c ≤ U) (hB : b*c ≤ U) : x*c ≤ U := by
  by_cases hc : 0 ≤ c
  · exact (mul_le_mul_of_nonneg_right hb hc).trans hB
  · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge hc)).trans hA

theorem mul_lower_endpoints {a b x c L : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hA : L ≤ a*c) (hB : L ≤ b*c) : L ≤ x*c := by
  by_cases hc : 0 ≤ c
  · exact hA.trans (mul_le_mul_of_nonneg_right ha hc)
  · exact hB.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge hc))

/-- Four corners suffice for multiplication even when either interval crosses zero. -/
theorem mul_four_corners {a b c d x y L U : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hl : L ≤ a*c ∧ L ≤ a*d ∧ L ≤ b*c ∧ L ≤ b*d)
    (hu : a*c ≤ U ∧ a*d ≤ U ∧ b*c ≤ U ∧ b*d ≤ U) :
    L ≤ x*y ∧ x*y ≤ U := by
  have la : L ≤ a*y := by
    simpa only [mul_comm] using mul_lower_endpoints (c := a) (L := L) hy.1 hy.2
      (by simpa only [mul_comm] using hl.1) (by simpa only [mul_comm] using hl.2.1)
  have lb : L ≤ b*y := by
    simpa only [mul_comm] using mul_lower_endpoints (c := b) (L := L) hy.1 hy.2
      (by simpa only [mul_comm] using hl.2.2.1) (by simpa only [mul_comm] using hl.2.2.2)
  have ua : a*y ≤ U := by
    simpa only [mul_comm] using mul_upper_endpoints (c := a) (U := U) hy.1 hy.2
      (by simpa only [mul_comm] using hu.1) (by simpa only [mul_comm] using hu.2.1)
  have ub : b*y ≤ U := by
    simpa only [mul_comm] using mul_upper_endpoints (c := b) (U := U) hy.1 hy.2
      (by simpa only [mul_comm] using hu.2.2.1) (by simpa only [mul_comm] using hu.2.2.2)
  exact ⟨mul_lower_endpoints hx.1 hx.2 la lb,mul_upper_endpoints hx.1 hx.2 ua ub⟩

/-- Positive denominator intervals reverse their endpoint order under reciprocation. -/
theorem reciprocal_bounds {c d y : ℝ} (hc : 0 < c) (hy : c ≤ y ∧ y ≤ d) :
    1/d ≤ 1/y ∧ 1/y ≤ 1/c := by
  have hy0 := hc.trans_le hy.1
  have hd0 := hy0.trans_le hy.2
  constructor
  · apply (div_le_div_iff₀ hd0 hy0).mpr
    simpa using hy.2
  · apply (div_le_div_iff₀ hy0 hc).mpr
    simpa using hy.1

/-- Four endpoint quotients bound division with a positive denominator interval. -/
theorem div_four_corners {a b c d x y L U : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hc : 0 < c) (hy : c ≤ y ∧ y ≤ d)
    (hl : L ≤ a/d ∧ L ≤ a/c ∧ L ≤ b/d ∧ L ≤ b/c)
    (hu : a/d ≤ U ∧ a/c ≤ U ∧ b/d ≤ U ∧ b/c ≤ U) :
    L ≤ x/y ∧ x/y ≤ U := by
  have h := mul_four_corners hx (reciprocal_bounds hc hy)
    (by simpa only [div_eq_mul_inv,one_mul] using hl)
    (by simpa only [div_eq_mul_inv,one_mul] using hu)
  simpa only [div_eq_mul_inv,one_mul] using h

/-- Signed floor and ceiling remain outward bounds after positive scaling. -/
theorem scaled_rounding {A C B : ℤ} {s x : ℝ} (hB : 0 < B) (hs : 0 < s)
    (hx : (A : ℝ)/((B : ℝ)*s) ≤ x ∧ x ≤ (C : ℝ)/((B : ℝ)*s)) :
    ((A/B : ℤ) : ℝ)/s ≤ x ∧ x ≤ ((-((-C)/B) : ℤ) : ℝ)/s := by
  have hl := div_le_div_of_nonneg_right (Certificate40.floor_div_lower A B hB) hs.le
  have hu := div_le_div_of_nonneg_right (Certificate40.ceil_div_upper C B hB) hs.le
  rw [div_div] at hl hu
  exact ⟨hl.trans hx.1,hx.2.trans hu⟩

/-- Addition is exact at a common scale; it introduces no rounding uncertainty. -/
theorem scaled_add_bounds {a b c d : ℤ} {s x y : ℝ}
    (hx : (a : ℝ)/s ≤ x ∧ x ≤ (b : ℝ)/s)
    (hy : (c : ℝ)/s ≤ y ∧ y ≤ (d : ℝ)/s) :
    ((a+c : ℤ) : ℝ)/s ≤ x+y ∧ x+y ≤ ((b+d : ℤ) : ℝ)/s := by
  push_cast
  rw [add_div,add_div]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

end TwinBrunSieve.Certificate41

