import TwinJacobsthal.GeneralPairedReduction

namespace TwinJacobsthal

/-- An attained maximum over distinct odd-prime supports. -/
def CoverExactOdd (k C : ℕ) : Prop :=
  (∀ ps : List ℕ, PrimeSupport ps → ps.length = k → 2 ∉ ps → maxCover ps ≤ C) ∧
  ∃ ps : List ℕ, PrimeSupport ps ∧ ps.length = k ∧ 2 ∉ ps ∧ maxCover ps = C

theorem maxCover_odd_le_from_small_coverings {ps : List ℕ} {n B : ℕ}
    (hps : PrimeSupport ps) (h2 : 2 ∉ ps) (hlen : ps.length = n)
    (hC0 : ∀ qs : List ℕ, PrimeSupport qs → qs.length = n →
      (∀ p ∈ qs, 5 ≤ p) → maxCover qs ≤ B)
    (hC1 : ∀ qs : List ℕ, PrimeSupport qs → qs.length + 1 = n →
      (∀ p ∈ qs, 5 ≤ p) → 3 * (maxCover qs + 1) ≤ B + 1) : maxCover ps ≤ B := by
  by_cases h3 : 3 ∈ ps
  · have hqs := hps.erase 3
    have hn2 : 2 ∉ ps.erase 3 := fun hh => h2 (List.mem_of_mem_erase hh)
    have hn3 : 3 ∉ ps.erase 3 := hps.1.not_mem_erase
    have hl3 := List.length_erase_of_mem h3
    have hp3 := List.length_pos_of_mem h3
    have he : maxCover ps + 1 = 3 * (maxCover (ps.erase 3) + 1) := by
      rw [← pairedJacobsthal_eq_maxCover_add_one hps,
        ← List.prod_erase h3, pairedJacobsthal_three hqs hn2 hn3]
    have hb := hC1 (ps.erase 3) hqs (by omega) (hqs.atLeastFive hn2 hn3)
    omega
  · exact hC0 ps hps hlen (hps.atLeastFive h2 h3)

theorem maxCover_cons_three_eq {ps : List ℕ} {C : ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) (hC : maxCover ps = C) :
    maxCover (3 :: ps) = 3*C + 2 := by
  have h := maxCover_insert_two_or_three hps h2 h3 (Or.inr rfl)
  rw [hC] at h
  omega

end TwinJacobsthal
