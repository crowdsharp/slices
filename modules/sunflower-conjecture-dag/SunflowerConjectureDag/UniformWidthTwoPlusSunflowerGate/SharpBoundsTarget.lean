import SunflowerConjectureDag.Specs

open scoped Classical

namespace SunflowerConjectureDag.UniformWidthTwoPlusSunflowerGate


theorem width_two_plus_sunflower_gate_ok : SunflowerConjectureDag.Specs.UniformWidthTwoPlusSunflowerGateSpec := by

  intro widthOne _packing _factorial tail r hr
  obtain ⟨C,hC,hTail⟩ := tail r hr
  refine ⟨C,by omega,?_⟩
  intro w hw F hF hCard
  by_cases h1 : w=1
  · subst w
    rw [Nat.pow_one] at hCard
    exact widthOne r hr F hF (by omega)
  · exact hTail w (by omega) F hF hCard


end SunflowerConjectureDag.UniformWidthTwoPlusSunflowerGate
