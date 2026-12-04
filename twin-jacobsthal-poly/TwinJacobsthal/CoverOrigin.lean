import TwinJacobsthal.PrimeCondensation
import TwinJacobsthal.FiniteClassSets

namespace TwinJacobsthal

/-- The manuscript's interval 0,...,M-1, with the same admissible classes. -/
def ZeroBasedCoverable (ps : List ℕ) (M : ℕ) : Prop :=
  ∃ u v : ℕ → ℤ, ParityCompatible ps u v ∧
    ∀ q : ℕ, q < M → ResidueHit ps u v q

/-- Changing the interval origin does not change which lengths are coverable. -/
theorem zeroBasedCoverable_iff (ps : List ℕ) (M : ℕ) :
    ZeroBasedCoverable ps M ↔ Coverable ps M := by
  constructor
  · rintro ⟨u, v, he, hc⟩
    refine ⟨fun p => u p + 1, fun p => v p + 1, ?_, ?_⟩
    · intro h2
      exact (show Int.ModEq 2 (u 2) (v 2) from he h2).add_right 1
    · intro q hq hqM
      have hh := (residueHit_translate ps u v (q - 1 : ℕ) 1).mpr (hc (q - 1) (by omega))
      have hcast : ((q - 1 : ℕ) : ℤ) + 1 = q := by omega
      simpa only [hcast] using hh
  · rintro ⟨u, v, he, hc⟩
    refine ⟨fun p => u p - 1, fun p => v p - 1, ?_, ?_⟩
    · intro h2
      exact (show Int.ModEq 2 (u 2) (v 2) from he h2).sub_right 1
    · intro q hq
      have hh := (residueHit_translate ps u v (q + 1 : ℕ) (-1)).mpr
        (hc (q + 1) (by omega) (by omega))
      simpa only [Nat.cast_add, Nat.cast_one, add_neg_cancel_right, sub_eq_add_neg] using hh

/-- Definition 1.1(3), with an explicit finite bound for the search maximum. -/
noncomputable def omegaTwo (ps : List ℕ) : ℕ :=
  @Nat.findGreatest (ZeroBasedCoverable ps) (Classical.decPred _) ps.prod

theorem omegaTwo_eq_maxCover (ps : List ℕ) : omegaTwo ps = maxCover ps := by
  have hf : ZeroBasedCoverable ps = Coverable ps :=
    funext fun M => propext (zeroBasedCoverable_iff ps M)
  exact congrArg (fun P : ℕ → Prop => @Nat.findGreatest P (Classical.decPred _) ps.prod) hf

theorem omegaTwo_attained (ps : List ℕ) : ZeroBasedCoverable ps (omegaTwo ps) := by
  rw [omegaTwo_eq_maxCover, zeroBasedCoverable_iff]
  exact maxCover_coverable

theorem zeroBasedCoverable_le_omegaTwo {ps : List ℕ} (hps : PrimeSupport ps)
    {M : ℕ} (hc : ZeroBasedCoverable ps M) : M ≤ omegaTwo ps := by
  rw [omegaTwo_eq_maxCover]
  exact coverable_le_maxCover hps ((zeroBasedCoverable_iff ps M).mp hc)

theorem omegaTwo_empty : omegaTwo [] = 0 := by
  rw [omegaTwo_eq_maxCover]
  have hc : Coverable [] (maxCover []) := maxCover_coverable
  have hps : PrimeSupport [] := ⟨by simp, by simp⟩
  have hlt := hc.lt_period hps
  simpa using Nat.eq_zero_of_le_zero (show maxCover [] ≤ 0 by simpa using hlt)

/-- The interval convention in Definition 1.1(3) agrees exactly with j2. -/
theorem pairedJacobsthal_eq_omegaTwo_add_one {ps : List ℕ} (hps : PrimeSupport ps) :
    pairedJacobsthal ps.prod = omegaTwo ps + 1 := by
  rw [omegaTwo_eq_maxCover, pairedJacobsthal_eq_maxCover_add_one hps]

theorem pairedJacobsthal_twice_omegaTwo {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) : pairedJacobsthal (2 * ps.prod) = 2 * omegaTwo ps + 2 := by
  rw [omegaTwo_eq_maxCover, pairedJacobsthal_twice_odd hps h2]
  omega

theorem pairedJacobsthal_three_omegaTwo {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    pairedJacobsthal (3 * ps.prod) = 3 * (omegaTwo ps + 1) := by
  rw [omegaTwo_eq_maxCover, pairedJacobsthal_three hps h2 h3]

theorem pairedJacobsthal_six_omegaTwo {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    pairedJacobsthal (6 * ps.prod) = 6 * (omegaTwo ps + 1) := by
  rw [omegaTwo_eq_maxCover, pairedJacobsthal_six hps h2 h3]

end TwinJacobsthal
