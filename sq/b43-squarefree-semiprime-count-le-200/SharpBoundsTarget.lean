import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Count of Squarefree Semiprimes #{1 ≤ n ≤ 200 : n = p · q with p < q Primes} ≥ C (`|{1 <= n <= 200 : exists p < q prime, p * q = n}| >= C  (48 -> sharp 56)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ p ∣ n ∧ p < n / p ∧ Nat.Prime (n / p))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem witnessAt (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : 1 ≤ p * q ∧ p * q ≤ 200 ∧ 2 ≤ p ∧ p ≤ p * q ∧ p < q) :
    p * q ∈ (Finset.Icc 1 200).filter (fun n => ∃ r ∈ Finset.Icc 2 n,
      Nat.Prime r ∧ r ∣ n ∧ r < n / r ∧ Nat.Prime (n / r)) := by
  obtain ⟨hmin, hmax, h₂, hle, hpq⟩ := h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hmin, hmax⟩, p, Finset.mem_Icc.mpr ⟨h₂, hle⟩,
    hp, dvd_mul_right p q, ?_⟩
  rw [Nat.mul_comm p, Nat.mul_div_left _ hp.pos]
  exact ⟨hpq, hq⟩

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (56 : ℝ) := by
  let F : Finset ℕ := ([6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86, 87, 91, 93, 94, 95, 106, 111, 115, 118, 119, 122, 123, 129, 133, 134, 141, 142, 143, 145, 146, 155, 158, 159, 161, 166, 177, 178, 183, 185, 187, 194] : List ℕ).toFinset
  have hsub : F ⊆ (Finset.Icc 1 200).filter (fun n => ∃ p ∈ Finset.Icc 2 n,
            Nat.Prime p ∧ p ∣ n ∧ p < n / p ∧ Nat.Prime (n/p)) := by
    intro n hn
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact witnessAt 2 3 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 5 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 7 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 5 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 7 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 11 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 13 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 11 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 17 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 7 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 19 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 13 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 23 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 17 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 11 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 19 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 29 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 31 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 13 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 23 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 37 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 7 11 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 41 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 17 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 43 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 29 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 7 13 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 31 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 47 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 19 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 53 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 37 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 23 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 59 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 7 17 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 61 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 41 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 43 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 7 19 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 67 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 47 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 71 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 11 13 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 29 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 73 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 31 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 79 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 53 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 7 23 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 83 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 59 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 89 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 3 61 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 5 37 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 11 17 (by norm_num) (by norm_num) (by decide)
    · exact witnessAt 2 97 (by norm_num) (by norm_num) (by decide)
  have hc : F.card = 56 := by decide +kernel
  have h := Finset.card_le_card hsub
  rw [hc] at h
  unfold target_pred
  exact (Nat.cast_le (α := ℝ)).2 h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
