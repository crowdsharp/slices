import CoordinatorV40Sieve112
import Pass76Counts

namespace TwinBrunSieve.Certificate112Counts
open Certificate112V40
open Certificate76 Certificate74 Certificate111Quarter
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
open private log_ge_269_tenths from Pass74Shift

/-- The combined denominator improves the retained denominator throughout
its original domain, so its positivity does not need a new numerical premise. -/
theorem retained_denominator_le_v40 {y : ℝ} (hy : 500000000000 ≤ y) :
    printedDenominator y ≤ v40Denominator y := by
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := by linarith only [log_ge_269_tenths hy]
  have he : printedDenominator y = (Real.log y)^2+(975373/100000)*Real.log y-
      530377/100000-(4920007/100)*y^(-(1/5:ℝ))-(9161/100)*y^(-(1/2:ℝ)) := by
    unfold printedDenominator printedShift
    field_simp [hl.ne']
    <;> ring
  rw [he]
  unfold v40Denominator
  have hm := min_le_right ((81423/50)*y^(-(1/8:ℝ))) ((4920007/100)*y^(-(1/5:ℝ)))
  have hp := Real.rpow_nonneg hy0.le (-(1/2:ℝ))
  linarith only [hm,hp,hl]

theorem v40_denominator_positive_from_threshold {y : ℝ} (hy : 500000000000 ≤ y) :
    0 < v40Denominator y :=
  (printed_denominator_positive hy).trans_le (retained_denominator_le_v40 hy)

theorem v40_cutoff_ge_three {y : ℝ} (hy : 500000000000 ≤ y) : 3 ≤ v40Cutoff y := by
  have hy0 : 0 < y := by linarith
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (v40_cutoff_positive hy0).le
  rw [v40Cutoff,← Real.rpow_mul_natCast (div_nonneg hy0.le v40_scale_positive.le)]
  norm_num [v40Scale]
  linarith only [hy]

end TwinBrunSieve.Certificate112Counts
