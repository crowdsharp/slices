import BanachNewtonRatesDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Classical

namespace BanachNewtonRatesDag.EuclideanFinTriangleAdapter


theorem euclid_fin_triangle_ok : BanachNewtonRatesDag.Specs.EuclideanFinTriangleAdapterSpec := by
  intro d a b c
  have h := norm_add_le (WithLp.toLp 2 (fun i => a i - b i) : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 (fun i => b i - c i))
  simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, sub_add_sub_cancel] using h

end BanachNewtonRatesDag.EuclideanFinTriangleAdapter
