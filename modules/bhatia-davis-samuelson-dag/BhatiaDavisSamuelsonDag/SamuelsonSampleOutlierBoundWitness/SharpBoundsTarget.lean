import BhatiaDavisSamuelsonDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BhatiaDavisSamuelsonDag.SamuelsonSampleOutlierBoundWitness

open Finset

theorem samuelson_outlier_ok : Specs.SamuelsonSampleOutlierBoundWitnessSpec := by
  classical
  intro n x i μ
  let r (j : Fin (n + 1)) := x j - μ
  let E : Finset (Fin (n + 1)) := univ.erase i
  have hmean : μ * ((n + 1 : ℕ) : ℝ) = ∑ j, x j :=
    div_mul_cancel₀ _ (by positivity)
  have hz : ∑ j, r j = 0 := by
    simp only [r, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm _ μ, hmean, sub_self]
  have hsplit := sum_erase_add univ r (mem_univ i)
  have hrest : ∑ j ∈ E, r j = -r i := by
    change (∑ j ∈ E, r j) + r i = ∑ j, r j at hsplit
    rw [hz] at hsplit
    linarith only [hsplit]
  have hcard : E.card = n := by
    simp [E, card_erase_of_mem (mem_univ i)]
  have hcs := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) r
  simp only [one_mul, one_pow, sum_const, hcard, nsmul_eq_mul, mul_one, hrest, neg_sq] at hcs
  have henergy := sum_erase_add univ (fun j => r j ^ 2) (mem_univ i)
  change (∑ j ∈ E, r j ^ 2) + r i ^ 2 = ∑ j, r j ^ 2 at henergy
  change r i ^ 2 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ j, r j ^ 2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (n : ℝ) * (r i ^ 2) + r i ^ 2 := by push_cast; ring
    _ ≤ (n : ℝ) * (r i ^ 2) + (n : ℝ) * ∑ j ∈ E, r j ^ 2 :=
      add_le_add le_rfl hcs
    _ = _ := by rw [← mul_add, add_comm (r i ^ 2), henergy]

#print axioms samuelson_outlier_ok
end BhatiaDavisSamuelsonDag.SamuelsonSampleOutlierBoundWitness
