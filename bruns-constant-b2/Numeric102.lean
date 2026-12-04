import Peak102

namespace TwinBrunSieve.Certificate102
open Certificate90Fourier MeasureTheory Set
open scoped BigOperators

def primitiveRat (m : ℕ) (b : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (2*m), (2*(-1:ℚ)^k/(2*k+2).factorial)*(b^(2*k+1)/(2*k+1:ℕ))

theorem primitiveRat_exact (m : ℕ) (b : ℚ) : (primitiveRat m b:ℝ)=peakPrimitive m b := by
  unfold primitiveRat peakPrimitive
  push_cast
  rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

end TwinBrunSieve.Certificate102
