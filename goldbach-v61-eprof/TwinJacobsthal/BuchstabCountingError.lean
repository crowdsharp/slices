import TwinJacobsthal.BuchstabRemainderStep

namespace TwinJacobsthal
open scoped BigOperators
variable {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The empty intersection is the whole universe, so it contributes no error. -/
theorem sieveWeightedCount_error_nontrivial (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (g w : ι → ℚ)
    (he : ∀ D ∈ Q.powerset.erase ∅,
      |((D.inf bad).card : ℚ) - Fintype.card α * ∏ p ∈ D, g p| ≤ ∏ p ∈ D, w p) :
    |sieveWeightedCount Q bad lam - Fintype.card α * sieveMain Q lam g| ≤
      nontrivialSieveRemainder Q lam w := by
  have hex : sieveWeightedCount Q bad lam - Fintype.card α * sieveMain Q lam g =
      ∑ D ∈ Q.powerset, lam D * (((D.inf bad).card : ℚ) -
        Fintype.card α * ∏ p ∈ D, g p) := by
    unfold sieveWeightedCount sieveMain
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    ring
  rw [hex]
  have hz : (∑ D ∈ Q.powerset, lam D * (((D.inf bad).card : ℚ) -
      Fintype.card α * ∏ p ∈ D, g p)) =
      ∑ D ∈ Q.powerset.erase ∅, lam D * (((D.inf bad).card : ℚ) -
      Fintype.card α * ∏ p ∈ D, g p) := by
    rw [← Finset.sum_erase_add Q.powerset _ (Finset.empty_mem_powerset Q)]
    simp
  rw [hz]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro D hD
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he D hD) (abs_nonneg _)

theorem sieve_count_lower_nontrivial (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (hl : SieveLower Q lam) (g w : ι → ℚ)
    (he : ∀ D ∈ Q.powerset.erase ∅,
      |((D.inf bad).card : ℚ) - Fintype.card α * ∏ p ∈ D, g p| ≤ ∏ p ∈ D, w p) :
    Fintype.card α * sieveMain Q lam g - nontrivialSieveRemainder Q lam w ≤
      (sieveSurvivors Finset.univ Q bad).card := by
  have h := (abs_le.mp (sieveWeightedCount_error_nontrivial Q bad lam g w he)).1
  have hc := sieveWeightedCount_lower Q bad lam hl
  linarith

theorem sieve_count_upper_nontrivial (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (hu : SieveUpper Q lam) (g w : ι → ℚ)
    (he : ∀ D ∈ Q.powerset.erase ∅,
      |((D.inf bad).card : ℚ) - Fintype.card α * ∏ p ∈ D, g p| ≤ ∏ p ∈ D, w p) :
    ((sieveSurvivors Finset.univ Q bad).card : ℚ) ≤
      Fintype.card α * sieveMain Q lam g + nontrivialSieveRemainder Q lam w := by
  have h := (abs_le.mp (sieveWeightedCount_error_nontrivial Q bad lam g w he)).2
  have hc := sieveWeightedCount_upper Q bad lam hu
  linarith

end TwinJacobsthal
