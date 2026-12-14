import WolstenholmePrimesDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WolstenholmePrimesDag.BabbageSquareCongruenceSmallPrimesWitness


theorem babbage_sq_le13_ok : WolstenholmePrimesDag.Specs.BabbageSquareCongruenceSmallPrimesWitnessSpec := by

  intro p hp hlo hhi
  interval_cases p <;> first | exact ((by decide : ¬ _) hp).elim | decide +kernel


end WolstenholmePrimesDag.BabbageSquareCongruenceSmallPrimesWitness
