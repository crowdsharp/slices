import EuclidEquidistantSimplexDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace EuclidEquidistantSimplexDag.HalfIdentityPlusAllOnesLinIndepWitness


theorem half_id_ones_lin_indep_ok : EuclidEquidistantSimplexDag.Specs.HalfIdentityPlusAllOnesLinIndepWitnessSpec := by
  classical
  intro d r u gram c hc
  let M := ∑ i : Fin r, c i
  have hrel (j : Fin r) : c j + M = 0 := by
    have h : (∑ i : Fin r, c i * ∑ k : Fin d, u i k * u j k) = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
    simp only [gram] at h
    have hpt (i : Fin r) :
        c i * (if i = j then 1 else (1 / 2 : ℝ)) =
          c i / 2 + (if i = j then c j / 2 else 0) := by
      by_cases hij : i = j
      · subst i
        simp
      · simp [hij, div_eq_mul_inv]
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    change M / 2 + c j / 2 = 0 at h
    linarith only [h]
  have hs : (∑ j : Fin r, (c j + M)) = 0 := Finset.sum_eq_zero (fun j _ => hrel j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  change M + (r : ℝ) * M = 0 at hs
  have hp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hz : M = 0 := (mul_eq_zero.mp (show ((r : ℝ) + 1) * M = 0 by linarith only [hs])).resolve_left hp.ne'
  intro i
  simpa only [hz, add_zero] using hrel i

end EuclidEquidistantSimplexDag.HalfIdentityPlusAllOnesLinIndepWitness
