import Goldbach.V61MidpointReadout
import Goldbach.V61MidpointThroughTier9

namespace Goldbach.MidpointSift

/-- Every even input from 16 through three trillion has the manuscript's
squarefree midpoint witness with the exact 0.92 exponent. -/
theorem midpoint_92_16_to_3000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 3000000000000) : MidpointWitness n :=
  finite_midpoint_join midpoint_P2_P2_le_38950080 he hn hu

end Goldbach.MidpointSift
