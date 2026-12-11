import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — MSS Kadison–Singer r = 2 Two-Partition Weaver Spectral Multiplier ((1 + √2)² / 2 = 3/2 + √2) (`mss-r2-weaver-barrier-factor`):
    Optimal MSS r = 2 barrier-shift balance constant inf_{t > 0} (1 + t)(1 + 2/t)/2 = 3/2 + sqrt(2). -/
def MssR2WeaverBarrierFactorBound (C : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ((1 + t) * (1 + 2 / t)) / 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : MssR2WeaverBarrierFactorBound (3998607/1372105) := by
  refine ⟨1393/985,by norm_num,?_⟩
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
