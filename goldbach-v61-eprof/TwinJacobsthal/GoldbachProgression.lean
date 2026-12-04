import TwinJacobsthal.GoldbachPadding
import TwinJacobsthal.TwoLevelSieve

namespace TwinJacobsthal

/-- An odd residue avoiding both zero and N modulo three. -/
def goldbachResidue (N : ℕ) : ℕ := if N % 3 = 1 then 5 else 1

/-- Number of points of the chosen progression strictly between zero and N. -/
def goldbachProgressionLength (N : ℕ) : ℕ := (N + 5 - goldbachResidue N) / 6

def goldbachProgressionPoint (N t : ℕ) : ℕ := 6*t + goldbachResidue N

theorem goldbachResidue_bounds (N : ℕ) : 1 ≤ goldbachResidue N ∧ goldbachResidue N ≤ 5 := by
  unfold goldbachResidue
  split <;> omega

/-- The chosen progression has the precise lower length needed by the cutoff. -/
theorem goldbachProgressionLength_bound {N : ℕ} (he : N % 2 = 0) :
    N ≤ 6 * goldbachProgressionLength N + 4 := by
  unfold goldbachProgressionLength goldbachResidue
  split <;> omega

theorem goldbachProgressionPoint_interior {N t : ℕ}
    (ht : t < goldbachProgressionLength N) :
    0 < goldbachProgressionPoint N t ∧ goldbachProgressionPoint N t < N := by
  have hr := goldbachResidue_bounds N
  unfold goldbachProgressionPoint goldbachProgressionLength at *
  omega

/-- Every progression point avoids the forbidden factors two and three on both sides. -/
theorem goldbachProgressionPoint_coprime_six {N t : ℕ} (he : N % 2 = 0)
    (ht : t < goldbachProgressionLength N) :
    Nat.Coprime (goldbachProgressionPoint N t * (N-goldbachProgressionPoint N t)) 6 := by
  obtain ⟨hx, hxN⟩ := goldbachProgressionPoint_interior ht
  have hleft : goldbachProgressionPoint N t % 6 = 1 ∨
      goldbachProgressionPoint N t % 6 = 5 := by
    unfold goldbachProgressionPoint goldbachResidue
    split <;> omega
  have hright : (N-goldbachProgressionPoint N t) % 6 = 1 ∨
      (N-goldbachProgressionPoint N t) % 6 = 5 := by
    by_cases hmod : N % 3 = 1
    · simp only [goldbachProgressionPoint, goldbachResidue, if_pos hmod] at *
      omega
    · simp only [goldbachProgressionPoint, goldbachResidue, if_neg hmod] at *
      omega
  have cop (x : ℕ) (hm : x % 6 = 1 ∨ x % 6 = 5) : Nat.Coprime x 6 := by
    change Nat.gcd x 6 = 1
    rw [Nat.gcd_comm x 6, Nat.gcd_rec]
    rcases hm with hm | hm <;> rw [hm] <;> decide
  exact Nat.coprime_mul_iff_left.mpr ⟨cop _ hleft, cop _ hright⟩

/-- The positions forbidden by one prime on the actual Goldbach progression. -/
def goldbachBadPositions (N p : ℕ) : Finset ℕ :=
  (Finset.range (goldbachProgressionLength N)).filter fun t =>
    p ∣ goldbachProgressionPoint N t * (N-goldbachProgressionPoint N t)

/-- Vanishing forces a support prime at every position on the chosen progression. -/
theorem goldbachProgressionPoint_hit {P N t : ℕ} (hP : Squarefree P)
    (he : N % 2 = 0) (hz : goldbachCount P N = 0)
    (ht : t < goldbachProgressionLength N) :
    ∃ p ∈ P.primeFactors, t ∈ goldbachBadPositions N p := by
  obtain ⟨hx, hxN⟩ := goldbachProgressionPoint_interior ht
  have h6 := goldbachProgressionPoint_coprime_six he ht
  have hnot : ¬ Nat.Coprime
      (goldbachProgressionPoint N t * (N-goldbachProgressionPoint N t)) P := by
    intro hc
    have hc6 : Nat.Coprime
        (goldbachProgressionPoint N t * (N-goldbachProgressionPoint N t)) (6*P) :=
      Nat.coprime_mul_iff_right.mpr ⟨h6, hc⟩
    obtain ⟨hl, hr⟩ := Nat.coprime_mul_iff_left.mp hc6
    have := goldbach_of_interior_pair hx hxN hl hr
    omega
  obtain ⟨p, hp, hd, hdP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  exact ⟨p, (Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr ⟨hp, hdP⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hd⟩⟩

/-- The actual full-support sieve is empty whenever the Goldbach count vanishes. -/
theorem goldbach_sieve_empty_of_zero {P N : ℕ} (hP : Squarefree P)
    (he : N % 2 = 0) (hz : goldbachCount P N = 0) :
    sieveSurvivors (Finset.range (goldbachProgressionLength N)) P.primeFactors
      (goldbachBadPositions N) = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨htU, htQ⟩ := mem_sieveSurvivors.mp ht
  obtain ⟨p, hp, htp⟩ := goldbachProgressionPoint_hit hP he hz (Finset.mem_range.mp htU)
  exact htQ p hp htp

/-- The two-core estimate is now attached to the actual Goldbach progression.
The remaining core and tail discrepancy estimates are explicit hypotheses. -/
theorem goldbach_twoLevel_vanishing_bound {P N : ℕ} (hP : Squarefree P)
    (he : N % 2 = 0) (hz : goldbachCount P N = 0)
    {Q₁ Q₂ : Finset ℕ} (h21 : Q₂ ⊆ Q₁)
    {rho₂ rhoMid E₁ E₂ : ℚ} {density weight : ℕ → ℚ}
    (hcore : (goldbachProgressionLength N : ℚ) * rho₂ * rhoMid - E₁ <
      (sieveSurvivors (Finset.range (goldbachProgressionLength N)) Q₁
        (goldbachBadPositions N)).card)
    (htail : ∀ p ∈ P.primeFactors \ Q₁,
      ((sieveSurvivors (Finset.range (goldbachProgressionLength N)) Q₂
        (goldbachBadPositions N) ∩ goldbachBadPositions N p).card : ℚ) ≤
        (goldbachProgressionLength N : ℚ) * rho₂ * density p + E₂ * weight p) :
    (goldbachProgressionLength N : ℚ) * rho₂ *
      (rhoMid - ∑ p ∈ P.primeFactors \ Q₁, density p) <
        E₁ + E₂ * ∑ p ∈ P.primeFactors \ Q₁, weight p :=
  twoLevel_sieve_vanishing_bound h21 (goldbach_sieve_empty_of_zero hP he hz) hcore htail

end TwinJacobsthal
