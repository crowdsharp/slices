import TwinJacobsthal.Pass127CenteredChain

namespace TwinJacobsthal.Pass127
open scoped BigOperators
open Pass124
noncomputable section
set_option maxHeartbeats 2500000

private theorem atom_nonneg (Q U : Finset ℕ) (hU : U ⊆ Q) (g : ℕ → ℚ)
    (hg0 : ∀ p ∈ Q, 0 ≤ g p) (hg1 : ∀ p ∈ Q, g p ≤ 1) : 0 ≤ sieveAtom Q U g := by
  unfold sieveAtom
  exact mul_nonneg (Finset.prod_nonneg (fun p hp => hg0 p (hU hp)))
    (Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hg1 p (Finset.mem_sdiff.mp hp).1)))

theorem sieve_main_upper_density (Q : Finset ℕ) (lam : Finset ℕ → ℚ) (g : ℕ → ℚ)
    (hu : SieveUpper Q lam) (hg0 : ∀ p ∈ Q, 0 ≤ g p) (hg1 : ∀ p ∈ Q, g p ≤ 1) :
    sieveDensity Q g ≤ sieveMain Q lam g := by
  rw [sieveMain_eq_theta_atoms, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset Q)]
  have h0 : sieveTheta lam ∅ * sieveAtom Q ∅ g = sieveDensity Q g := by
    simp [sieveAtom, sieveDensity, hu.1]
  rw [h0]
  have hs : 0 ≤ ∑ U ∈ Q.powerset.erase ∅, sieveTheta lam U * sieveAtom Q U g := by
    apply Finset.sum_nonneg
    intro U hU
    have hne := (Finset.mem_erase.mp hU).1
    have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
    exact mul_nonneg (hu.2 U hsub (Finset.nonempty_iff_ne_empty.mpr hne))
      (atom_nonneg Q U hsub g hg0 hg1)
  linarith

theorem sieve_main_lower_density (Q : Finset ℕ) (lam : Finset ℕ → ℚ) (g : ℕ → ℚ)
    (hl : SieveLower Q lam) (hg0 : ∀ p ∈ Q, 0 ≤ g p) (hg1 : ∀ p ∈ Q, g p ≤ 1) :
    sieveMain Q lam g ≤ sieveDensity Q g := by
  rw [sieveMain_eq_theta_atoms, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset Q)]
  have h0 : sieveTheta lam ∅ * sieveAtom Q ∅ g = sieveDensity Q g := by
    simp [sieveAtom, sieveDensity, hl.1]
  rw [h0]
  have hs : (∑ U ∈ Q.powerset.erase ∅, sieveTheta lam U * sieveAtom Q U g) ≤ 0 := by
    apply Finset.sum_nonpos
    intro U hU
    have hne := (Finset.mem_erase.mp hU).1
    have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
    exact mul_nonpos_of_nonpos_of_nonneg (hl.2 U hsub (Finset.nonempty_iff_ne_empty.mpr hne))
      (atom_nonneg Q U hsub g hg0 hg1)
  linarith

private theorem two_density_lt_one {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {p : ℕ} (hp : p ∈ Q) : 2 / (p : ℚ) < 1 := by
  have h : (5 : ℚ) ≤ p := by exact_mod_cast hQ p hp
  exact (div_lt_one (by linarith : (0 : ℚ) < p)).mpr (by linarith)

theorem finite_density_pos (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 5 ≤ p) :
    0 < sieveDensity Q (fun p => 2 / (p : ℚ)) :=
  sieveDensity_pos _ _ (fun p hp => two_density_lt_one hQ hp)

theorem upper_candidate_excess_nonneg {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    (a : BuchstabCandidate true Q) :
    0 ≤ a.main - sieveDensity Q (fun p => 2 / (p : ℚ)) := by
  have hu := (show BuchstabExtendedBudget true Q a.weights a.budget from a.certificate).upper
  have h := sieve_main_upper_density Q a.weights (fun p => 2 / (p : ℚ)) hu
    (by intro p hp; positivity) (fun p hp => (two_density_lt_one hQ hp).le)
  exact sub_nonneg.mpr (h.trans a.main_bound)

/-- This also covers the explicit zero lower fallback and negative enclosures. -/
theorem lower_candidate_deficit_nonneg {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    (a : BuchstabCandidate false Q) :
    0 ≤ sieveDensity Q (fun p => 2 / (p : ℚ)) - a.main := by
  by_cases hp : 0 < a.main
  · have hl := (a.normalized_of_main_pos hp).lower
    have h := sieve_main_lower_density Q a.weights (fun p => 2 / (p : ℚ)) hl
      (by intro p hp; positivity) (fun p hp => (two_density_lt_one hQ hp).le)
    exact sub_nonneg.mpr (a.main_bound.trans h)
  · exact sub_nonneg.mpr ((le_of_not_gt hp).trans (finite_density_pos Q hQ).le)

theorem lower_step_centered {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q)
    (a : BuchstabCandidate false Q) (b : BuchstabCandidate true Q) (ha : a.weights ∅ = 1) :
    sieveDensity (insert p Q) (fun q => 2 / (q : ℚ)) - (lowerStep hp a b ha).main =
      (sieveDensity Q (fun q => 2 / (q : ℚ)) - a.main) +
      (2 / (p : ℚ)) * (b.main - sieveDensity Q (fun q => 2 / (q : ℚ))) := by
  simp only [lowerStep, sieveDensity, Finset.prod_insert hp]
  ring

theorem upper_step_centered {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q)
    (a : BuchstabCandidate true Q) (b : BuchstabCandidate false Q) :
    (upperStep hp a b).main - sieveDensity (insert p Q) (fun q => 2 / (q : ℚ)) =
      (a.main - sieveDensity Q (fun q => 2 / (q : ℚ))) +
      (2 / (p : ℚ)) * (sieveDensity Q (fun q => 2 / (q : ℚ)) - b.main) := by
  simp only [upperStep, sieveDensity, Finset.prod_insert hp]
  ring

end
end TwinJacobsthal.Pass127
