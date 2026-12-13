-- Adapted from albenweeks, CrowdSharp record 7601 (noise-to-signal ratio 4).
import W12MinimaxRidgeNsr7Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W12MinimaxRidgeNsr7Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness


theorem ridge_bias_var_id_ok : W12MinimaxRidgeNsr7Dag.Specs.ZeroMeanShrinkageBiasVarianceIdentityWitnessSpec := by
  intro d n θ prob ξ hmass hmean
  have hcoord (i : Fin d) :
      (∑ s : Fin n, prob s * (((1 : ℝ) / 8) * (θ i + ξ s i) - θ i)^2) =
        (1 / 64 : ℝ) * ((∑ s : Fin n, prob s * (ξ s i)^2) + (49 : ℝ) * (θ i)^2) := by
    calc
      _ = ∑ s : Fin n, ((1 / 64 : ℝ) * (prob s * (ξ s i)^2) -
          ((2 * 7 / 64 : ℝ) * θ i) * (prob s * ξ s i) +
          ((1 / 64 : ℝ) * (49 : ℝ) * (θ i)^2) * prob s) :=
        Finset.sum_congr rfl fun _ _ => by ring1
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hmean i, hmass, mul_zero, sub_zero, mul_one]
        ring1
  have hnoise : (∑ i : Fin d, ∑ s : Fin n, prob s * (ξ s i)^2) =
      ∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i)^2) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin d, ∑ s : Fin n, prob s * (((1 : ℝ) / 8) * (θ i + ξ s i) - θ i)^2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hcoord, ← Finset.mul_sum, Finset.sum_add_distrib, hnoise]

end W12MinimaxRidgeNsr7Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness

#print axioms W12MinimaxRidgeNsr7Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness.ridge_bias_var_id_ok
