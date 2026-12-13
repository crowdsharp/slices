import ExpanderMixingDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ExpanderMixingDag.CenteredIndicatorAdapter


theorem centered_indicator_ok : ExpanderMixingDag.Specs.CenteredIndicatorAdapterSpec := by
  classical
  intro n d adj S T hn hsym hreg
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let I (U : Finset (Fin n)) (u : Fin n) : ℝ := if u ∈ U then 1 else 0
  let W (u v : Fin n) : ℝ := if adj u v = true then 1 else 0
  let a := (S.card : ℝ) / (n : ℝ)
  let b := (T.card : ℝ) / (n : ℝ)
  have hI (U : Finset (Fin n)) : (∑ u : Fin n, I U u) = (U.card : ℝ) := by
    change (∑ u : Fin n, if u ∈ U then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have row (u : Fin n) : (∑ v : Fin n, W u v) = (d : ℝ) := by
    change (∑ v : Fin n, if adj u v = true then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter]
    simp [hreg u]
  have col (v : Fin n) : (∑ u : Fin n, W u v) = (d : ℝ) := by
    have hs (u : Fin n) : W u v = W v u := by simp only [W, hsym u v]
    simpa only [hs] using row v
  have left (f : Fin n → ℝ) :
      (∑ u : Fin n, ∑ v : Fin n, f u * W u v) = (∑ u : Fin n, f u) * (d : ℝ) := by
    simp_rw [← Finset.mul_sum, row, Finset.sum_mul]
  have right (f : Fin n → ℝ) :
      (∑ u : Fin n, ∑ v : Fin n, f v * W u v) = (∑ v : Fin n, f v) * (d : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, col, Finset.sum_mul]
  refine ⟨?_, ?_, ?_⟩
  · change (∑ u : Fin n, (I S u - a)) = _
    rw [Finset.sum_sub_distrib, hI]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]
    field_simp
    ring
  · change (∑ u : Fin n, (I S u - a) ^ 2) = _
    have hsq (u : Fin n) : (I S u - a) ^ 2 = (1 - 2 * a) * I S u + a ^ 2 := by
      by_cases hu : u ∈ S <;> simp [I, hu] <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hI,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]
    field_simp
    ring
  · have hex (u v : Fin n) :
        (if adj u v = true then Specs.centeredInd n S u * Specs.centeredInd n T v else 0) =
          I S u * I T v * W u v - (I S u * b) * W u v -
          (a * I T v) * W u v + (a * b) * W u v := by
      change (if adj u v = true then (I S u - a) * (I T v - b) else 0) = _
      by_cases h : adj u v = true <;> simp [W, h] <;> ring
    change (∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then
      Specs.centeredInd n S u * Specs.centeredInd n T v else 0)) =
      (∑ u : Fin n, ∑ v : Fin n, I S u * I T v * W u v) - _
    simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [left (fun u => I S u * b), right (fun v => a * I T v), left (fun _ => a * b)]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hI, hI]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a, b]
    field_simp
    ring

end ExpanderMixingDag.CenteredIndicatorAdapter
