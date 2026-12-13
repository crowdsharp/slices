import HappyEndingDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace HappyEndingDag.CrossProductOrientationAdapter


theorem cross_product_orientation_ok : HappyEndingDag.Specs.CrossProductOrientationAdapterSpec := by
  intro p q r
  unfold Specs.cross2D
  constructor <;> ring

end HappyEndingDag.CrossProductOrientationAdapter
