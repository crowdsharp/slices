import BealFermatCatalanDag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace BealFermatCatalanDag.CatalanSharpnessAndUnitBaseWitness


theorem catalan_sharpness_beal_ok : BealFermatCatalanDag.Specs.CatalanSharpnessAndUnitBaseWitnessSpec := by
  refine ⟨by decide, fun m hm => Or.inl ?_⟩
  rw [← pow_mul, pow_one, Nat.mul_comm m 3, pow_succ, mul_two]

end BealFermatCatalanDag.CatalanSharpnessAndUnitBaseWitness
