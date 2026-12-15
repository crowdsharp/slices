import ShannonKraftCodingDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace ShannonKraftCodingDag.ShannonLengthsKraftFeasibleWitness


theorem shannon_kraft_feas_ok : ShannonKraftCodingDag.Specs.ShannonLengthsKraftFeasibleWitnessSpec := by
  classical
  intro M P ℓ hP hmass hlen
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : (∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ ∑ i : Fin M, P i from h.trans_eq hmass
  apply Finset.sum_le_sum
  intro i _
  apply (Real.log_le_log_iff (pow_pos (by norm_num) _) (hP i)).mp
  rw [Real.log_pow, one_div, Real.log_inv]
  have h := (div_le_iff₀ hlog).mp (show -Real.log (P i) / Real.log 2 ≤ (ℓ i : ℝ) by
    rw [neg_div]
    exact hlen i)
  linarith only [h]

end ShannonKraftCodingDag.ShannonLengthsKraftFeasibleWitness
