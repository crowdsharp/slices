import TwinJacobsthal.SieveMainExpansion
import TwinJacobsthal.IntervalSieveBounds

namespace TwinJacobsthal
open scoped BigOperators
variable {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]

def sieveWeightedCount (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) : ℚ :=
  ∑ D ∈ Q.powerset, lam D * (D.inf bad).card

omit [DecidableEq ι] in
/-- The exact sum of the divisor weights over the finite universe. -/
theorem sieveWeightedCount_eq_theta (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) :
    sieveWeightedCount Q bad lam = ∑ x : α, sieveTheta lam (Q.filter fun p => x ∈ bad p) := by
  classical
  have hc (D : Finset ι) : ((D.inf bad).card : ℚ) =
      ∑ x : α, if ∀ p ∈ D, x ∈ bad p then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [mem_finite_inf]
  unfold sieveWeightedCount
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he : (Q.filter fun p => x ∈ bad p).powerset =
      Q.powerset.filter (fun D => ∀ p ∈ D, x ∈ bad p) := by
    ext D
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨fun p hp => (Finset.mem_filter.mp (h hp)).1,
      fun p hp => (Finset.mem_filter.mp (h hp)).2⟩,
      fun h p hp => Finset.mem_filter.mpr ⟨h.1 hp, h.2 p hp⟩⟩
  simp only [sieveTheta, he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D _
  split_ifs <;> simp

theorem sieveWeightedCount_lower (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (hl : SieveLower Q lam) :
    sieveWeightedCount Q bad lam ≤ (sieveSurvivors Finset.univ Q bad).card := by
  classical
  rw [sieveWeightedCount_eq_theta]
  have hc : ((sieveSurvivors Finset.univ Q bad).card : ℚ) =
      ∑ x : α, if (Q.filter fun p => x ∈ bad p) = ∅ then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [mem_sieveSurvivors, Finset.filter_eq_empty_iff]
  rw [hc]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with he
  · simp [he, hl.1]
  · exact hl.2 _ (Finset.filter_subset _ _) (Finset.nonempty_iff_ne_empty.mpr he)

theorem sieveWeightedCount_upper (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (hu : SieveUpper Q lam) :
    ((sieveSurvivors Finset.univ Q bad).card : ℚ) ≤ sieveWeightedCount Q bad lam := by
  classical
  rw [sieveWeightedCount_eq_theta]
  have hc : ((sieveSurvivors Finset.univ Q bad).card : ℚ) =
      ∑ x : α, if (Q.filter fun p => x ∈ bad p) = ∅ then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [mem_sieveSurvivors, Finset.filter_eq_empty_iff]
  rw [hc]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with he
  · simp [he, hu.1]
  · exact hu.2 _ (Finset.filter_subset _ _) (Finset.nonempty_iff_ne_empty.mpr he)

omit [Fintype α] [DecidableEq α] in
def sieveRemainder (Q : Finset ι) (lam : Finset ι → ℚ) (weight : ι → ℚ) : ℚ :=
  ∑ D ∈ Q.powerset, |lam D| * ∏ p ∈ D, weight p

omit [DecidableEq ι] in
/-- The weighted remainder follows from actual intersection discrepancies. -/
theorem sieveWeightedCount_error (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (L : ℚ) (g weight : ι → ℚ)
    (he : ∀ D ∈ Q.powerset,
      |((D.inf bad).card : ℚ) - L * ∏ p ∈ D, g p| ≤ ∏ p ∈ D, weight p) :
    |sieveWeightedCount Q bad lam - L * sieveMain Q lam g| ≤ sieveRemainder Q lam weight := by
  have hex : sieveWeightedCount Q bad lam - L * sieveMain Q lam g =
      ∑ D ∈ Q.powerset, lam D * (((D.inf bad).card : ℚ) - L * ∏ p ∈ D, g p) := by
    unfold sieveWeightedCount sieveMain
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    ring
  rw [hex]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro D hD
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he D hD) (abs_nonneg _)

theorem sieve_count_lower_main (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (hl : SieveLower Q lam) (L : ℚ) (g weight : ι → ℚ)
    (he : ∀ D ∈ Q.powerset,
      |((D.inf bad).card : ℚ) - L * ∏ p ∈ D, g p| ≤ ∏ p ∈ D, weight p) :
    L * sieveMain Q lam g - sieveRemainder Q lam weight ≤
      (sieveSurvivors Finset.univ Q bad).card := by
  have h := (abs_le.mp (sieveWeightedCount_error Q bad lam L g weight he)).1
  have hc := sieveWeightedCount_lower Q bad lam hl
  linarith

theorem sieve_count_upper_main (Q : Finset ι) (bad : ι → Finset α)
    (lam : Finset ι → ℚ) (hu : SieveUpper Q lam) (L : ℚ) (g weight : ι → ℚ)
    (he : ∀ D ∈ Q.powerset,
      |((D.inf bad).card : ℚ) - L * ∏ p ∈ D, g p| ≤ ∏ p ∈ D, weight p) :
    ((sieveSurvivors Finset.univ Q bad).card : ℚ) ≤
      L * sieveMain Q lam g + sieveRemainder Q lam weight := by
  have h := (abs_le.mp (sieveWeightedCount_error Q bad lam L g weight he)).2
  have hc := sieveWeightedCount_upper Q bad lam hu
  linarith

end TwinJacobsthal
