import Pass56MixedRemainder
import Pass52CutoffCoefficient

namespace TwinBrunSieve.Certificate56
open Set Certificate52 Certificate53 Certificate55
open scoped BigOperators

theorem siftingCutoff_scale_bound_sharp {x : ℝ} (hx : 0 ≤ x) :
    siftingCutoff x ≤ (1021813/2500000)*Real.sqrt x := by
  rw [siftingCutoff_eq_explicit_sqrt]
  have hs := Real.sq_sqrt (show 0 ≤ x/(748251/125000) by positivity)
  have hr := Real.sq_sqrt hx
  have hr0 := Real.sqrt_nonneg x
  have hq0 := Real.sqrt_nonneg (x/(748251/125000))
  nlinarith

end TwinBrunSieve.Certificate56
