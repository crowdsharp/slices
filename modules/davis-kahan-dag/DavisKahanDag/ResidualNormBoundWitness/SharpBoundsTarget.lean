import DavisKahanDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace DavisKahanDag.ResidualNormBoundWitness


theorem residual_norm_bound_ok : DavisKahanDag.Specs.ResidualNormBoundWitnessSpec := by
  intro n r u δ hu hδ
  let R : ℝ := ∑ i : Fin n, (r i) ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => sq_nonneg (r i)
  have hδsq : δ ^ 2 ≤ R := by
    rw [← sq_abs δ, ← Real.sq_sqrt hR]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ _
  calc
    _ ≤ ∑ i : Fin n, 2 * ((δ * u i) ^ 2 + (r i) ^ 2) := Finset.sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (δ * u i + r i)]
    _ = 2 * (δ ^ 2 + R) := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_one]
    _ ≤ 4 * R := by linarith

end DavisKahanDag.ResidualNormBoundWitness
