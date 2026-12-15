import ShannonKraftCodingDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace ShannonKraftCodingDag.KraftGibbsEntropyLowerWitness


theorem kraft_gibbs_lower_ok : ShannonKraftCodingDag.Specs.KraftGibbsEntropyLowerWitnessSpec := by
  classical
  intro M P ℓ _ hP hmass hK
  let q (i : Fin M) := (1 / 2 : ℝ) ^ (ℓ i)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq (i : Fin M) : 0 < q i := pow_pos (by norm_num) _
  have hpoint (i : Fin M) :
      P i * (Real.log (q i) - Real.log (P i)) ≤ q i - P i := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq i) (hP i))
    rw [Real.log_div (hq i).ne' (hP i).ne'] at h
    refine (mul_le_mul_of_nonneg_left h (hP i).le).trans_eq ?_
    field_simp [(hP i).ne']
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  have hqlog (i : Fin M) : Real.log (q i) = -((ℓ i : ℝ) * Real.log 2) := by
    simp [q, Real.log_pow, one_div, Real.log_inv, mul_neg]
  simp only [hqlog, mul_sub, mul_neg, ← mul_assoc, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_mul, hmass] at h
  have hh : (∑ i, q i) ≤ 1 := hK
  apply le_of_mul_le_mul_right _ hlog
  rw [neg_mul, Finset.sum_mul]
  simp only [mul_assoc, div_mul_cancel₀ _ hlog.ne']
  linarith only [h, hh]

end ShannonKraftCodingDag.KraftGibbsEntropyLowerWitness
