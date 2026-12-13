import EuclidMullinDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace EuclidMullinDag.CoveredSmallPrimesEuclidMullinWitness


theorem euclid_mullin_covered_7primes_ok : EuclidMullinDag.Specs.CoveredSmallPrimesEuclidMullinWitnessSpec := by
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by norm_num [Specs.euclidMullin, Specs.euclidMullinProd]⟩
  · exact ⟨6, by norm_num [Specs.euclidMullin, Specs.euclidMullinProd]⟩
  · exact ⟨2, by norm_num [Specs.euclidMullin, Specs.euclidMullinProd]⟩
  · exact ⟨4, by norm_num [Specs.euclidMullin, Specs.euclidMullinProd]⟩
  · exact ⟨3, by norm_num [Specs.euclidMullin, Specs.euclidMullinProd]⟩
  · exact ⟨5, by norm_num [Specs.euclidMullin, Specs.euclidMullinProd]⟩

end EuclidMullinDag.CoveredSmallPrimesEuclidMullinWitness
