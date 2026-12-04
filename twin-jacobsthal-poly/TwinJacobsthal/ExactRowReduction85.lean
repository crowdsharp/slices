import TwinJacobsthal.OddCoverReduction
import TwinJacobsthal.SmallGoldbachBounds
import TwinJacobsthal.RadicalReduction

namespace TwinJacobsthal

private theorem exclusions85 {ps : List ℕ} (h : ∀ p ∈ ps, 5 ≤ p) : 2 ∉ ps ∧ 3 ∉ ps := by
  constructor <;> intro hm
  · have := h 2 hm; omega
  · have := h 3 hm; omega

/-- Two consecutive attained covering maxima determine the odd maximum. -/
theorem coverExactOdd_of_consecutive {k a b : ℕ} (ha : CoverExactAtLeastFive k a)
    (hb : CoverExactAtLeastFive (k+1) b) : CoverExactOdd (k+1) (max b (3*a+2)) := by
  constructor
  · intro ps hp hn h2
    apply maxCover_odd_le_from_small_coverings hp h2 hn
    · intro qs hq hl h5
      exact (hb.1 qs hq hl h5).trans (le_max_left _ _)
    · intro qs hq hl h5
      have := ha.1 qs hq (by omega) h5
      omega
  · by_cases hc : 3*a+2 ≤ b
    · rw [max_eq_left hc]
      obtain ⟨ps,hp,hl,h5,he⟩ := hb.2
      exact ⟨ps,hp,hl,(exclusions85 h5).1,he⟩
    · rw [max_eq_right (by omega)]
      obtain ⟨ps,hp,hl,h5,he⟩ := ha.2
      obtain ⟨h2,h3⟩ := exclusions85 h5
      exact ⟨3::ps,hp.cons_prime Nat.prime_three h3,by simp [hl],by simp [h2],
        maxCover_cons_three_eq hp h2 h3 he⟩

/-- Three consecutive attained maxima for primes at least five determine the paired maximum.
Each of the three entries has a squarefree attaining support. -/
theorem generalPairedExact_of_consecutive {k a b c : ℕ} (ha : CoverExactAtLeastFive k a)
    (hb : CoverExactAtLeastFive (k+1) b) (hc : CoverExactAtLeastFive (k+2) c) :
    GeneralPairedExact (k+2) (max (c+1) (max (3*(b+1)) (6*(a+1)))) := by
  apply generalPairedExact_of_supports
  · intro ps hp hn
    apply pairedJacobsthal_le_from_small_coverings hp hn
    · intro qs hq hl h5
      have := hc.1 qs hq hl h5
      omega
    · intro qs hq hl h5
      have := hb.1 qs hq (by omega) h5
      omega
    · intro qs hq hl h5
      have := ha.1 qs hq (by omega) h5
      omega
  · by_cases htop : max (3*(b+1)) (6*(a+1)) ≤ c+1
    · rw [max_eq_left htop]
      obtain ⟨ps,hp,hl,_,he⟩ := hc.2
      exact ⟨ps,hp,hl,by rw [pairedJacobsthal_eq_maxCover_add_one hp,he]⟩
    · rw [max_eq_right (by omega : c+1 ≤ max (3*(b+1)) (6*(a+1)))]
      by_cases hmid : 6*(a+1) ≤ 3*(b+1)
      · rw [max_eq_left hmid]
        obtain ⟨ps,hp,hl,h5,he⟩ := hb.2
        obtain ⟨h2,h3⟩ := exclusions85 h5
        refine ⟨3::ps,hp.cons_prime Nat.prime_three h3,by simp [hl],?_⟩
        simpa only [List.prod_cons,he] using pairedJacobsthal_three hp h2 h3
      · rw [max_eq_right (by omega)]
        obtain ⟨ps,hp,hl,h5,he⟩ := ha.2
        obtain ⟨h2,h3⟩ := exclusions85 h5
        have hp3 := hp.cons_prime Nat.prime_three h3
        refine ⟨2::3::ps,hp3.cons_prime Nat.prime_two (by simp [h2]),by simp [hl],?_⟩
        simpa only [List.prod_cons,← Nat.mul_assoc,he] using pairedJacobsthal_six hp h2 h3

end TwinJacobsthal
