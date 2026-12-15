import BellmanForestEscapeDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace BellmanForestEscapeDag.OriginTranslationInvarianceBellmanAdapter


theorem origin_shift_bellman_ok : BellmanForestEscapeDag.Specs.OriginTranslationInvarianceBellmanAdapterSpec := by
  intro m w w₀
  have h (i j : Fin (m + 1)) (a : Fin 2) :
      w₀ i a - w₀ j a = w i a - w j a := by
    dsimp [w₀]
    ring
  constructor
  · simp only [Specs.CurveDirectionalWidthAtLeastOne, h]
  · simp only [Specs.PolygonalLength, h]

end BellmanForestEscapeDag.OriginTranslationInvarianceBellmanAdapter
