import Goldbach.IntervalDivision

/-! The source's nonnegative square branch, used for squared logarithms.
This module does not claim to model the other two sq branches. -/
namespace Goldbach
namespace FixedPoint

def squareNonneg (s : ℤ) (I : Interval) : Interval :=
  ⟨I.lo*I.lo/s,ceilDiv (I.hi*I.hi) s⟩

theorem squareNonneg_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hx : Contains s I x) :
    Contains s (squareNonneg s I) (x^2) := by
  have hh := mulCode_sound hs hx hx
  simpa only [mulCode, if_pos (And.intro hlo hlo), squareNonneg, pow_two] using hh

theorem squareNonneg_lo_ge_scale {s : ℤ} (hs : 0 < s) {I : Interval} (hlo : s ≤ I.lo) :
    s ≤ (squareNonneg s I).lo := by
  change s ≤ I.lo*I.lo/s
  apply (Int.le_ediv_iff_mul_le hs).mpr
  nlinarith

end FixedPoint
end Goldbach
