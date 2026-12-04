import TwinJacobsthal.PrimePoolSearch
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TwinJacobsthal

theorem support_5 : PrimeSupport [5] := by decide +kernel
theorem support_5_7 : PrimeSupport [5, 7] := by decide +kernel
theorem support_5_7_11 : PrimeSupport [5, 7, 11] := by decide +kernel

theorem pool_reject_one : poolSearch 3 [] 1 (List.range 3) = false := by decide +kernel
theorem pool_reject_two : poolSearch 5 [] 2 (List.range 5) = false := by decide +kernel
theorem pool_reject_three : poolSearch 11 [5, 7] 3 (List.range 11) = false := by decide +kernel

theorem maxCover_5 : maxCover [5] = 2 := by
  apply maxCover_eq_of_coverSearch support_5
  · decide +kernel
  · decide +kernel

theorem maxCover_5_7 : maxCover [5, 7] = 4 := by
  apply maxCover_eq_of_coverSearch support_5_7
  · decide +kernel
  · decide +kernel

theorem maxCover_5_7_11 : maxCover [5, 7, 11] = 10 := by
  have hlo : 10 ≤ maxCover [5, 7, 11] := coverable_le_maxCover support_5_7_11
    ((coverSearch_range_correct support_5_7_11 10).mp (by decide +kernel))
  have hpool : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∈ [5, 7] ∨ 11 ≤ p := by
    intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  have hhi := maxCover_lt_of_poolSearch_false (by decide : 0 < 11)
    support_5_7_11 hpool pool_reject_three
  omega

/-- A universal bound and an attaining support, without an assumed supremum. -/
def CoverExactAtLeastFive (k C : ℕ) : Prop :=
  (∀ ps : List ℕ, PrimeSupport ps → ps.length = k →
    (∀ p ∈ ps, 5 ≤ p) → maxCover ps ≤ C) ∧
  ∃ ps : List ℕ, PrimeSupport ps ∧ ps.length = k ∧
    (∀ p ∈ ps, 5 ≤ p) ∧ maxCover ps = C

theorem cover_atLeastFive_one : CoverExactAtLeastFive 1 2 := by
  constructor
  · intro ps hps hlen h5
    have hno : poolSearch 3 [] ps.length (List.range 3) = false := by
      rw [hlen]; exact pool_reject_one
    have := maxCover_lt_of_poolSearch_false (by decide : 0 < 3) hps
      (fun p hp => Or.inr (by have := h5 p hp; omega)) hno
    omega
  · exact ⟨[5], support_5, rfl, by simp, maxCover_5⟩

theorem cover_atLeastFive_two : CoverExactAtLeastFive 2 4 := by
  constructor
  · intro ps hps hlen h5
    have hno : poolSearch 5 [] ps.length (List.range 5) = false := by
      rw [hlen]; exact pool_reject_two
    have := maxCover_lt_of_poolSearch_false (by decide : 0 < 5) hps
      (fun p hp => Or.inr (h5 p hp)) hno
    omega
  · exact ⟨[5, 7], support_5_7, rfl, by simp, maxCover_5_7⟩

theorem cover_atLeastFive_three : CoverExactAtLeastFive 3 10 := by
  constructor
  · intro ps hps hlen h5
    have hpool (p : ℕ) (hp : p ∈ ps) : p ∈ [5, 7] ∨ 11 ≤ p := by
      by_cases hbig : 11 ≤ p
      · exact Or.inr hbig
      · left
        have hprime := hps.2 p hp
        have hp5 := h5 p hp
        interval_cases p <;> norm_num at * <;> revert hprime <;> decide +kernel
    have hno : poolSearch 11 [5, 7] ps.length (List.range 11) = false := by
      rw [hlen]; exact pool_reject_three
    have := maxCover_lt_of_poolSearch_false (by decide : 0 < 11) hps hpool hno
    omega
  · exact ⟨[5, 7, 11], support_5_7_11, rfl, by simp, maxCover_5_7_11⟩

theorem pairedJacobsthal_210 : pairedJacobsthal 210 = 30 := by
  have h := pairedJacobsthal_six support_5_7 (by decide) (by decide)
  rw [maxCover_5_7] at h
  exact h

theorem pairedJacobsthal_2310 : pairedJacobsthal 2310 = 66 := by
  have h := pairedJacobsthal_six support_5_7_11 (by decide) (by decide)
  rw [maxCover_5_7_11] at h
  exact h

theorem pairedJacobsthal_1155 : pairedJacobsthal 1155 = 33 := by
  have h := pairedJacobsthal_three support_5_7_11 (by decide) (by decide)
  rw [maxCover_5_7_11] at h
  exact h

/-- A further fixed-modulus failure of primorial optimality, with both upper
and lower values now proved, rather than just a gap witness. -/
theorem third_primorial_counterexample :
    pairedJacobsthal 210 = 30 ∧ pairedJacobsthal 1155 = 33 ∧ 30 < 33 :=
  ⟨pairedJacobsthal_210, pairedJacobsthal_1155, by decide⟩

end TwinJacobsthal
