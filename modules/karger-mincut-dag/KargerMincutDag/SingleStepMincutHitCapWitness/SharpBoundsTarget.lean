import KargerMincutDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace KargerMincutDag.SingleStepMincutHitCapWitness


theorem single_step_karger_hit_ok : KargerMincutDag.Specs.SingleStepMincutHitCapWitnessSpec := by
  intro n W S c hn hc _ hdegrees hcut
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htotal : (n : ℝ) * c ≤ ∑ i : Fin n, ∑ j : Fin n, W i j := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hdegrees i)
  have hp : 0 < (1/2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j) :=
    mul_pos (by norm_num) ((mul_pos hn0 hc).trans_le htotal)
  apply (div_le_div_iff₀ hp hn0).mpr
  have hscaled := mul_le_mul_of_nonneg_right hcut hn0.le
  nlinarith only [hscaled, htotal]

end KargerMincutDag.SingleStepMincutHitCapWitness
