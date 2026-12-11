import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.BigOperators

open Classical

namespace SharpBounds

/-- Semiprime Reciprocal Prefix Sum ∑_{1 ≤ n ≤ 100, Ω(n) = 2} 1/n ≥ C (`sum_{1 <= n <= 100, Omega(n) = 2} 1/n >= C  (5/4 = 1.25 -> sharp 1.3548686...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter (fun n => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p * q = n)).sum (fun n => (1 : ℝ) / (n : ℝ)))

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (13457686265057351533/9932834949506399700 : ℝ) := by
  let F : Finset ℕ := ([4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33, 34, 35, 38, 39, 46, 49, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86, 87, 91, 93, 94, 95] : List ℕ).toFinset
  have hsub : F ⊆ (Finset.Icc 1 100).filter (fun n => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=n) := by
    intro n hn
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [Finset.mem_filter]
    · exact ⟨by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 11, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 11, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 17, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 19, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 23, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, 7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 17, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 11, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 19, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 29, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 31, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 23, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 37, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, 11, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 41, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 17, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 43, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 29, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, 13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, 31, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, 47, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 19, by norm_num, by norm_num, by norm_num⟩
  have hsum : (∑ n ∈ F, (1 : ℚ)/(n:ℚ)) = (13457686265057351533/9932834949506399700 : ℚ) := by decide +kernel
  have hR : (∑ n ∈ F, (1 : ℝ)/(n:ℝ)) = (13457686265057351533/9932834949506399700 : ℝ) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) hsum
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using h
  unfold target_pred
  rw [← hR]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
