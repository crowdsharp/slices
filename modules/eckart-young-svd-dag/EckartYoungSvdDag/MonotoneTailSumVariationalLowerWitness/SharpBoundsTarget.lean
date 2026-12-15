import EckartYoungSvdDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

namespace EckartYoungSvdDag.MonotoneTailSumVariationalLowerWitness

/- Uses the threshold argument from the albenweeks capped-tail lemma #5624. -/
theorem monotone_tail_var_ok : Specs.MonotoneTailSumVariationalLowerWitnessSpec := by
  classical
  intro n k w q hk hq hw hmass
  by_cases hkn : k = n
  · subst k
    have hempty : (Finset.univ.filter (fun i : Fin n => n ≤ i.val)) = ∅ := by
      ext i
      simp [Nat.not_le_of_lt i.isLt]
    rw [hempty, Finset.sum_empty]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq i).1 (hq i).2.1)
  let c := w ⟨k, by omega⟩
  let head (i : Fin n) : ℝ := if i.val < k then 1 else 0
  have hhead : (∑ i, head i) = (k : ℝ) := by
    simp only [head, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hk]
  have hcomplement : (∑ i : Fin n, (1 - q i)) = (k : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hmass, sub_sub_cancel]
  have pointwise (i : Fin n) :
      (if k ≤ i.val then w i else 0) ≤ w i * q i + c * ((1 - q i) - head i) := by
    by_cases hki : k ≤ i.val
    · have hi : w i ≤ c := hw ⟨k, by omega⟩ i hki
      simp only [ite_eq_left hki, head, ite_eq_right (Nat.not_lt.mpr hki), sub_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hq i).2.2)]
    · have hi : c ≤ w i := hw i ⟨k, by omega⟩ (Nat.le_of_lt (Nat.lt_of_not_ge hki))
      simp only [ite_eq_right hki, head, ite_eq_left (Nat.lt_of_not_ge hki)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (hq i).2.1]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hhead, hcomplement,
    sub_self, mul_zero, add_zero] at total
  rw [Finset.sum_filter]
  exact total

#print axioms monotone_tail_var_ok
end EckartYoungSvdDag.MonotoneTailSumVariationalLowerWitness
