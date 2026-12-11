import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Count of Squarefree Semiprimes #{1 ≤ n ≤ 200 : n = p · q with p < q Primes} ≥ C (`|{1 <= n <= 200 : exists p < q prime, p * q = n}| >= C  (48 -> sharp 56)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ p ∣ n ∧ p < n / p ∧ Nat.Prime (n / p))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (56 : ℝ) := by
  let F : Finset ℕ := ([6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86, 87, 91, 93, 94, 95, 106, 111, 115, 118, 119, 122, 123, 129, 133, 134, 141, 142, 143, 145, 146, 155, 158, 159, 161, 166, 177, 178, 183, 185, 187, 194] : List ℕ).toFinset
  have hsub : F ⊆ (Finset.Icc 1 200).filter (fun n => ∃ p ∈ Finset.Icc 2 n,
            Nat.Prime p ∧ p ∣ n ∧ p < n / p ∧ Nat.Prime (n/p)) := by
    intro n hn
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [Finset.mem_filter]
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hc : F.card = 56 := by decide +kernel
  have h := Finset.card_le_card hsub
  rw [hc] at h
  unfold target_pred
  exact (Nat.cast_le (α := ℝ)).2 h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
