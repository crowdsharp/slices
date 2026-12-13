import CflLaxStabilityDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Classical

namespace CflLaxStabilityDag.EuclideanMinkowskiStepWitness


theorem euclidean_minkowski_step_ok : CflLaxStabilityDag.Specs.EuclideanMinkowskiStepWitnessSpec := by
  intro N x y
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using h

end CflLaxStabilityDag.EuclideanMinkowskiStepWitness
