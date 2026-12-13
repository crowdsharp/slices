import OreHarmonicDivisorDag.Specs

open scoped Classical

namespace OreHarmonicDivisorDag.EvenOreHarmonic6And28And140Witness


theorem even_ore_6_28_140_ok : OreHarmonicDivisorDag.Specs.EvenOreHarmonic6And28And140WitnessSpec := by
  unfold Specs.EvenOreHarmonic6And28And140WitnessSpec Specs.divSum Specs.divCount
  decide

end OreHarmonicDivisorDag.EvenOreHarmonic6And28And140Witness
