import Goldbach.IntegerLogBounds

/-! Integer endpoint bounds propagated through the rounded interval operations. -/
namespace Goldbach
namespace FixedPoint

theorem mulCode_bounds_of_products {s l u : ℤ} (hs : 0 < s) {I J : Interval}
    (hl : l*s ≤ I.lo*J.lo ∧ l*s ≤ I.lo*J.hi ∧ l*s ≤ I.hi*J.lo ∧ l*s ≤ I.hi*J.hi)
    (hu : I.lo*J.lo ≤ u*s ∧ I.lo*J.hi ≤ u*s ∧ I.hi*J.lo ≤ u*s ∧ I.hi*J.hi ≤ u*s) :
    l ≤ (mulCode s I J).lo ∧ (mulCode s I J).hi ≤ u := by
  unfold mulCode
  split_ifs
  · exact ⟨(Int.le_ediv_iff_mul_le hs).mpr hl.1,(ceilDiv_le_iff_mul hs).mpr hu.2.2.2⟩
  · constructor
    · apply (Int.le_ediv_iff_mul_le hs).mpr
      change l*s ≤ mulLower I J
      simpa only [mulLower,le_min_iff,and_assoc] using hl
    · apply (ceilDiv_le_iff_mul hs).mpr
      change mulUpper I J ≤ u*s
      simpa only [mulUpper,max_le_iff,and_assoc] using hu

theorem product_signed_box {s l u x y : ℤ} (hl0 : l ≤ 0) (hu0 : 0 ≤ u)
    (hx : l ≤ x ∧ x ≤ u) (hy : 0 ≤ y ∧ y ≤ s) : l*s ≤ x*y ∧ x*y ≤ u*s := by
  constructor
  · exact (mul_le_mul_of_nonpos_left hy.2 hl0).trans (mul_le_mul_of_nonneg_right hx.1 hy.1)
  · exact (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (mul_le_mul_of_nonneg_left hy.2 hu0)

theorem mulCode_signed_box {s l u : ℤ} (hs : 0 < s) (hl0 : l ≤ 0) (hu0 : 0 ≤ u)
    {I J : Interval} (hIl : l ≤ I.lo ∧ I.lo ≤ u) (hIh : l ≤ I.hi ∧ I.hi ≤ u)
    (hJl : 0 ≤ J.lo ∧ J.lo ≤ s) (hJh : 0 ≤ J.hi ∧ J.hi ≤ s) :
    l ≤ (mulCode s I J).lo ∧ (mulCode s I J).hi ≤ u := by
  have hll := product_signed_box hl0 hu0 hIl hJl
  have hlh := product_signed_box hl0 hu0 hIl hJh
  have hhl := product_signed_box hl0 hu0 hIh hJl
  have hhh := product_signed_box hl0 hu0 hIh hJh
  exact mulCode_bounds_of_products hs ⟨hll.1,hlh.1,hhl.1,hhh.1⟩ ⟨hll.2,hlh.2,hhl.2,hhh.2⟩

theorem rational_unit_bounds {s n d : ℤ} (hs : 0 < s) (hd : 0 < d)
    (hn : 0 ≤ n) (hnd : n ≤ d) : 0 ≤ (rational s n d).lo ∧ (rational s n d).hi ≤ s := by
  constructor
  · exact Int.ediv_nonneg (mul_nonneg hs.le hn) hd.le
  · exact (ceilDiv_le_iff_mul hd).mpr (mul_le_mul_of_nonneg_left hnd hs.le)

end FixedPoint
end Goldbach
