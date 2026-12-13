import EuclidEquidistantSimplexDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EuclidEquidistantSimplexDag.EquidistantGramMatrixHalfIdentityWitness

theorem equidist_gram_half_ok : Specs.EquidistantGramMatrixHalfIdentityWitnessSpec := by
  intro d r pts hdist
  intro u i j
  have hnorm (a : Fin r) : ∑ k, u a k ^ 2 = 1 := by
    exact hdist a.succ 0 (Fin.succ_ne_zero _)
  by_cases h : i = j
  · subst j
    simpa only [ite_true, eq_self, pow_two] using hnorm i
  · rw [ite_eq_right h]
    have hcross : ∑ k, (u i k - u j k) ^ 2 = 1 := by
      calc
        _ = ∑ k : Fin d, (pts i.succ k - pts j.succ k) ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [u]
          ring
        _ = 1 := hdist _ _ (fun e => h (Fin.succ_injective _ e))
    have hpolar : (∑ k, u i k ^ 2) + (∑ k, u j k ^ 2) - (∑ k, (u i k - u j k) ^ 2) =
        2 * ∑ k, u i k * u j k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    linarith only [hpolar, hnorm i, hnorm j, hcross]

end EuclidEquidistantSimplexDag.EquidistantGramMatrixHalfIdentityWitness

#print axioms EuclidEquidistantSimplexDag.EquidistantGramMatrixHalfIdentityWitness.equidist_gram_half_ok
