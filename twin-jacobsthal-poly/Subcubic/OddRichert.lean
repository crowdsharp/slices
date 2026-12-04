import Oppermann.Richert

/-! Preserve oddness in the original Q = {2} Richert argument. No new analytic
input is used: sifting at z > 2 already removes all even integers. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

def oddAlmostPrimeSet (A : Finset ℕ) (k : ℕ) : Finset ℕ :=
  A.filter (fun a => Odd a ∧ omega a ≤ k)

theorem sifted_odd {z : ℝ} {a : ℕ} (hz : 2 < z) (ha : Sifted z a) : Odd a := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact ha 2 Nat.prime_two hz

theorem odd_count_pos_implies_witness {A : Finset ℕ} {k : ℕ}
    (h : (0 : ℝ) < (oddAlmostPrimeSet A k).card) :
    ∃ a ∈ A, Odd a ∧ omega a ≤ k := by
  have hn : 0 < (oddAlmostPrimeSet A k).card := by exact_mod_cast h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hn
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

theorem richert_finite_counting {A : Finset ℕ} {k : ℕ} {k₂ z y : ℝ}
    (hz : 2 < z) (hpos : ∀ a ∈ A, 0 < a) (hy : 1 < y) (hk₂ : 1 < k₂)
    (hlam : 0 ≤ (k : ℝ) + 1 - k₂)
    (hsize : ∀ a ∈ A, Real.log a ≤ k₂ * Real.log y) :
    ((k : ℝ) + 1 - k₂) * (siftedSet A z).card -
        (∑ p ∈ primeWindow z y, logWeight y p * (divisibleSet (siftedSet A z) p).card) ≤
      (k : ℝ) * (oddAlmostPrimeSet A k).card +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ) := by
  classical
  let S := siftedSet A z
  have hSA : S ⊆ A := Finset.filter_subset _ _
  have hpoint : ∀ a ∈ S, richertWeight k k₂ z y a ≤
      (if omega a ≤ k then (k : ℝ) else 0) +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, if p^2 ∣ a then (1 : ℝ) else 0 := by
    intro a ha
    exact richert_pointwise_counting (hpos a (hSA ha)) hy hk₂ hlam
      (Finset.mem_filter.1 ha).2 (hsize a (hSA ha))
  have hsum := Finset.sum_le_sum hpoint
  have hright : (∑ a ∈ S, ((if omega a ≤ k then (k : ℝ) else 0) +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, if p^2 ∣ a then (1 : ℝ) else 0)) =
      (k : ℝ) * (almostPrimeSet S k).card +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, ((divisibleSet S (p^2)).card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_predicate_indicator S (fun a => omega a ≤ k) (k : ℝ),
      sum_divisibility_indicators S (primeWindow z y) (fun p => p^2) (fun _ => 1)]
    simp only [one_mul, almostPrimeSet]
  rw [hright, richert_sum_identity] at hsum
  have hcount : ((almostPrimeSet S k).card : ℝ) ≤ (oddAlmostPrimeSet A k).card := by
    have hsub : almostPrimeSet S k ⊆ oddAlmostPrimeSet A k := by
      intro a ha
      obtain ⟨haS, hω⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hSA haS, sifted_odd hz (Finset.mem_filter.mp haS).2, hω⟩
    exact_mod_cast Finset.card_le_card hsub
  have hsquares : (∑ p ∈ primeWindow z y, ((divisibleSet S (p^2)).card : ℝ)) ≤
      ∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun a => p^2 ∣ a) hSA)
  have hc := mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hsq := mul_le_mul_of_nonneg_left hsquares hlam
  dsimp only [S] at hsum hc hsq
  linarith

/-- Equation (18): the finite Richert counting inequality with all sums instantiated. -/
theorem richert_counting {A : Finset ℕ} {k : ℕ} {k₂ z y : ℝ}
    (hz : 2 < z) (hpos : ∀ a ∈ A, 0 < a) (hk : 0 < k) (hy : 1 < y) (hk₂ : 1 < k₂)
    (hlam : 0 ≤ (k : ℝ) + 1 - k₂)
    (hsize : ∀ a ∈ A, Real.log a ≤ k₂ * Real.log y) :
    (((k : ℝ) + 1 - k₂) / k) * (siftedSet A z).card -
        (1 / (k : ℝ)) * (∑ p ∈ primeWindow z y,
          logWeight y p * (siftedSet (divisibleSet A p) z).card) -
        (((k : ℝ) + 1 - k₂) / k) *
          (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ)) ≤
      (oddAlmostPrimeSet A k).card := by
  have h := richert_finite_counting hz hpos hy hk₂ hlam hsize
  simp_rw [divisible_sifted_comm] at h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ = (((k : ℝ) + 1 - k₂) * (siftedSet A z).card -
        (∑ p ∈ primeWindow z y, logWeight y p * (siftedSet (divisibleSet A p) z).card) -
        ((k : ℝ) + 1 - k₂) * (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ))) / k := by ring
    _ ≤ _ := (div_le_iff₀ hkpos).2 (by linarith)

/-- Lemma 4.1 with the paper's real-power cutoffs and any upper bound `X > 1` on `A`. -/
theorem richert_counting_rpow {A : Finset ℕ} {k : ℕ} {X k₁ k₂ : ℝ}
    (hz : 2 < X ^ (1/k₁)) (hpos : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, (a : ℝ) ≤ X)
    (hX : 1 < X) (hk : 0 < k) (hk₂ : 1 < k₂) (hk₂k : k₂ < (k : ℝ) + 1) :
    (((k : ℝ) + 1 - k₂) / k) * (siftedSet A (X ^ (1/k₁))).card -
        (1 / (k : ℝ)) * (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
          logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) -
        (((k : ℝ) + 1 - k₂) / k) *
          (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), ((divisibleSet A (p^2)).card : ℝ)) ≤
      (oddAlmostPrimeSet A k).card := by
  obtain ⟨hy, hsize⟩ := richert_size_bound hX (by linarith : 0 < k₂) hpos hmax
  exact richert_counting hz hpos hk hy hk₂ (by linarith) hsize

end Subcubic
