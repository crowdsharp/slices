import Oppermann.Richert
import Mathlib.Order.Interval.Finset.Nat

/-! The paper's finite Oppermann intervals and their relation to the bridge predicates. -/
namespace Oppermann

def lowerInterval (n : ℕ) : Finset ℕ := Finset.Ioo (n^2) (n * (n+1))
def upperInterval (n : ℕ) : Finset ℕ := Finset.Ioo (n * (n+1)) ((n+1)^2)

theorem mem_lowerInterval {n a : ℕ} : a ∈ lowerInterval n ↔ Lower n a := by
  simp [lowerInterval, Lower]

theorem mem_upperInterval {n a : ℕ} : a ∈ upperInterval n ↔ Upper n a := by
  simp [upperInterval, Upper]

theorem lowerInterval_card (n : ℕ) : (lowerInterval n).card = n - 1 := by
  simp only [lowerInterval, Nat.card_Ioo]
  have he : n * (n+1) = n^2 + n := by ring
  rw [he, Nat.add_sub_cancel_left]

theorem upperInterval_card (n : ℕ) : (upperInterval n).card = n := by
  simp only [upperInterval, Nat.card_Ioo]
  have he : (n+1)^2 = n * (n+1) + (n+1) := by ring
  rw [he, Nat.add_sub_cancel_left]
  omega

theorem lowerInterval_positive {n a : ℕ} (ha : a ∈ lowerInterval n) : 0 < a := by
  have h := (mem_lowerInterval.1 ha).1
  omega

theorem upperInterval_positive {n a : ℕ} (ha : a ∈ upperInterval n) : 0 < a := by
  have h := (mem_upperInterval.1 ha).1
  omega

theorem lowerInterval_bounds {n a : ℕ} (ha : a ∈ lowerInterval n) :
    n^2 < a ∧ a ≤ n^2 + 2*n := by
  obtain ⟨hl, hu⟩ := mem_lowerInterval.1 ha
  constructor
  · exact hl
  · nlinarith

theorem upperInterval_bounds {n a : ℕ} (ha : a ∈ upperInterval n) :
    n^2 < a ∧ a ≤ n^2 + 2*n := by
  obtain ⟨hl, hu⟩ := mem_upperInterval.1 ha
  constructor <;> nlinarith

theorem almostPrimeSet_card_pos_iff {A : Finset ℕ} {k : ℕ} :
    0 < (almostPrimeSet A k).card ↔ ∃ a ∈ A, omega a ≤ k := by
  rw [Finset.card_pos]
  simp [Finset.Nonempty, almostPrimeSet]

theorem bothAlmostPrime_iff_interval_counts {n k : ℕ} :
    BothAlmostPrime k n ↔
      0 < (almostPrimeSet (lowerInterval n) k).card ∧
      0 < (almostPrimeSet (upperInterval n) k).card := by
  rw [almostPrimeSet_card_pos_iff, almostPrimeSet_card_pos_iff]
  simp only [BothAlmostPrime, mem_lowerInterval, mem_upperInterval]

theorem interval_real_count_pos_implies_witness {A : Finset ℕ} {k : ℕ}
    (h : (0 : ℝ) < (almostPrimeSet A k).card) : ∃ a ∈ A, omega a ≤ k := by
  apply almostPrimeSet_card_pos_iff.1
  exact_mod_cast h

theorem lowerInterval_nonempty {n : ℕ} (hn : 2 ≤ n) : (lowerInterval n).Nonempty := by
  apply Finset.card_pos.1
  rw [lowerInterval_card]
  omega

theorem upperInterval_nonempty {n : ℕ} (hn : 1 ≤ n) : (upperInterval n).Nonempty := by
  apply Finset.card_pos.1
  rw [upperInterval_card]
  exact hn

/-- Finite interval bounds supply the real-variable `X` hypotheses of Lemma 5.2. -/
theorem interval_max_real_bounds {A : Finset ℕ} {n : ℕ} (hA : A.Nonempty)
    (hbounds : ∀ a ∈ A, n^2 < a ∧ a ≤ n^2 + 2*n) :
    (n : ℝ)^2 < (A.max' hA : ℝ) ∧
      (A.max' hA : ℝ) ≤ (n : ℝ)^2 + 2 * Real.sqrt ((n : ℝ)^2) := by
  obtain ⟨hl, hu⟩ := hbounds (A.max' hA) (A.max'_mem hA)
  constructor
  · exact_mod_cast hl
  · rw [Real.sqrt_sq (Nat.cast_nonneg n)]
    exact_mod_cast hu

theorem lowerInterval_max_real_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)^2 < ((lowerInterval n).max' (lowerInterval_nonempty hn) : ℝ) ∧
      ((lowerInterval n).max' (lowerInterval_nonempty hn) : ℝ) ≤
        (n : ℝ)^2 + 2 * Real.sqrt ((n : ℝ)^2) := by
  exact interval_max_real_bounds (lowerInterval_nonempty hn) (fun _ ha => lowerInterval_bounds ha)

theorem upperInterval_max_real_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^2 < ((upperInterval n).max' (upperInterval_nonempty hn) : ℝ) ∧
      ((upperInterval n).max' (upperInterval_nonempty hn) : ℝ) ≤
        (n : ℝ)^2 + 2 * Real.sqrt ((n : ℝ)^2) := by
  exact interval_max_real_bounds (upperInterval_nonempty hn) (fun _ ha => upperInterval_bounds ha)

end Oppermann
