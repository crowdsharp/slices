import AlonJaegerTarsiDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

namespace AlonJaegerTarsiDag.PrimeThreeCounterexampleSharpnessWitness

open AlonJaegerTarsiDag.Specs

/-- The finite row test adapts CrowdSharp lemma record 2088 by albenweeks. -/
theorem prime_three_counterexample_ajt_ok : PrimeThreeCounterexampleSharpnessWitnessSpec := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]
  refine ⟨M, ?_, ?_⟩
  · dsimp only [M]
    rw [Matrix.det_fin_two]
    decide
  · rintro ⟨x, hx, hout⟩
    have hrow : ∀ y : Fin 2 → ZMod 3, y 0 ≠ 0 → y 1 ≠ 0 →
        (M 0 0 * y 0 + M 0 1 * y 1 = 0) ∨ (M 1 0 * y 0 + M 1 1 * y 1 = 0) := by
      dsimp only [M]
      decide
    rcases hrow x (hx 0) (hx 1) with h | h
    · exact hout 0 ((Fin.sum_univ_two _).trans h)
    · exact hout 1 ((Fin.sum_univ_two _).trans h)

#print axioms prime_three_counterexample_ajt_ok

end AlonJaegerTarsiDag.PrimeThreeCounterexampleSharpnessWitness
