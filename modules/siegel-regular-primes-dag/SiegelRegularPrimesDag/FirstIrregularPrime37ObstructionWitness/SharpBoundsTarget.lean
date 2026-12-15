import SiegelRegularPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SiegelRegularPrimesDag.FirstIrregularPrime37ObstructionWitness

open SiegelRegularPrimesDag.Specs

theorem p37_first_irregular_ok : SiegelRegularPrimesDag.Specs.FirstIrregularPrime37ObstructionWitnessSpec := by
  refine ⟨by norm_num, ?_⟩
  intro h
  have hn := h.2.2 16 (by decide) (by decide)
  apply hn
  decide +kernel

end SiegelRegularPrimesDag.FirstIrregularPrime37ObstructionWitness
