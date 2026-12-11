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

/-- Semiprime Supply #{n ∈ [101, 300] : n = pq, p ≤ q Prime} ≥ C (`|{n in [101, 300] : exists p <= q prime, n = p * q}| >= C  (exact count = 60 semiprimes)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 101 300).filter (fun n => ∃ p ∈ Finset.Icc 2 300, ∃ q ∈ Finset.Icc p 300, Nat.Prime p ∧ Nat.Prime q ∧ p * q = n)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (60 : ℝ) := by
  let F : Finset ℕ := ([106, 111, 115, 118, 119, 121, 122, 123, 129, 133, 134, 141, 142, 143, 145, 146, 155, 158, 159, 161, 166, 169, 177, 178, 183, 185, 187, 194, 201, 202, 203, 205, 206, 209, 213, 214, 215, 217, 218, 219, 221, 226, 235, 237, 247, 249, 253, 254, 259, 262, 265, 267, 274, 278, 287, 289, 291, 295, 298, 299] : List ℕ).toFinset
  have hsub : F ⊆ (Finset.Icc 101 300).filter (fun n => ∃ p ∈ Finset.Icc 2 300,
            ∃ q ∈ Finset.Icc p 300, Nat.Prime p ∧ Nat.Prime q ∧ p*q=n) := by
    intro n hn
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply explicitFilterMember
    · exact ⟨by norm_num, 2, by norm_num, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 13, by norm_num, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 13, by norm_num, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 13, by norm_num, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, by norm_num, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 17, by norm_num, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 13, by norm_num, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hc : F.card = 60 := by decide +kernel
  have h := Finset.card_le_card hsub
  rw [hc] at h
  unfold target_pred
  exact (Nat.cast_le (α := ℝ)).2 h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
