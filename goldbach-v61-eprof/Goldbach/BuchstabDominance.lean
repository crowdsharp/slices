import Goldbach.BuchstabDensity
import Goldbach.NormalizedWeightComparison
import Goldbach.OddDensityBaseline

/-! Exact two-root domination of the normalized finite Buchstab loss.
The comparison includes primes dividing M; no coprimality of M is assumed. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem sieveDensity_le_goldbachDensity (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) : LogDP.sieveDensity P ≤ goldbachDensity M P := by
  have h := mul_le_mul_of_nonneg_left (one_le_goldbachJLoss M hP)
    (LogDP.sieveDensity_pos (fun p hp => by have := hP p hp; omega)).le
  simpa only [mul_one, sieveDensity_mul_goldbachJLoss M hP] using h

theorem goldbachDensity_le_one (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) : goldbachDensity M P ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have hnu : (nu M p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M p).2
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
  · intro p hp
    exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem goldbachDensity_split (M : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    goldbachDensity M T = goldbachDensity M S * goldbachDensity M (T \ S) := by
  unfold goldbachDensity
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]

theorem sieveDensity_split {S T : Finset ℕ} (hST : S ⊆ T) :
    LogDP.sieveDensity T = LogDP.sieveDensity S * LogDP.sieveDensity (T \ S) := by
  unfold LogDP.sieveDensity
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]

theorem goldbachDensity_ratio_le_baseline (M : ℕ) {S T : Finset ℕ}
    (hST : S ⊆ T) (hT : ∀ p ∈ T, 5 ≤ p) :
    goldbachDensity M S / goldbachDensity M T ≤
      LogDP.sieveDensity S / LogDP.sieveDensity T := by
  have hS : ∀ p ∈ S, 5 ≤ p := fun p hp => hT p (hST hp)
  have hD : ∀ p ∈ T \ S, 5 ≤ p := fun p hp => hT p (Finset.mem_sdiff.mp hp).1
  have hS0 := goldbachDensity_pos M hS
  have hS1 := LogDP.sieveDensity_pos (fun p hp => by have := hS p hp; omega)
  have hD1 := LogDP.sieveDensity_pos (fun p hp => by have := hD p hp; omega)
  rw [goldbachDensity_split M hST, sieveDensity_split hST]
  simpa only [div_mul_cancel_left₀ hS0.ne', div_mul_cancel_left₀ hS1.ne', one_div] using
    (one_div_le_one_div_of_le hD1 (sieveDensity_le_goldbachDensity M hD))

theorem goldbach_normalizedJ_bounds (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    0 < goldbachDensity M P * divisorSum P (goldbachH M) W ∧
      goldbachDensity M P * divisorSum P (goldbachH M) W ≤ 1 := by
  have hpos := goldbachDensity_pos M (fun p hp => (hP p hp).2)
  refine ⟨mul_pos hpos (goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW), ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (LogDP.supportSum_le_euler (P := P) (fun p _ => goldbachH_nonneg M p) W) hpos.le
  simpa only [supportSum_eq_divisorSum (fun p hp => (hP p hp).1),
    LogDP.eulerMass, goldbachDensity_mul_euler M (fun p hp => (hP p hp).2)] using h

theorem normalizedJ_pos_of_one_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, 3 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    0 < LogDP.normalizedJ P W :=
  (LogDP.sieveDensity_pos hP).trans_le (LogDP.density_le_normalizedJ hP hW)

theorem goldbach_reciprocal_gap_bounds (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    0 ≤ 1/(goldbachDensity M P * divisorSum P (goldbachH M) W)-1 ∧
      1/(goldbachDensity M P * divisorSum P (goldbachH M) W)-1 ≤
        1/LogDP.normalizedJ P W-1 := by
  have hb := goldbach_normalizedJ_bounds M hP hW
  constructor
  · exact sub_nonneg.mpr ((one_le_div hb.1).mpr hb.2)
  · apply sub_le_sub_right
    exact one_div_le_one_div_of_le
      (normalizedJ_pos_of_one_le (fun p hp => by have := (hP p hp).2; omega) hW)
      (normalizedJ_le_goldbach_normalizedJ M hP (by linarith))

end ArithmeticSupports
namespace SelbergCounting
open ArithmeticSupports

/-- The manuscript's normalized Buchstab summand comparison, including
the density ratio and the local root count. -/
theorem buchstab_normalized_summand_dominance (M : ℕ) {S T : Finset ℕ}
    (hST : S ⊆ T) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (q : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    0 ≤ ((nu M q : ℝ)/q)*(goldbachDensity M S/goldbachDensity M T)*
        (1/(goldbachDensity M S*divisorSum S (goldbachH M) W)-1) ∧
    ((nu M q : ℝ)/q)*(goldbachDensity M S/goldbachDensity M T)*
        (1/(goldbachDensity M S*divisorSum S (goldbachH M) W)-1) ≤
      (2/q)*(LogDP.sieveDensity S/LogDP.sieveDensity T)*
        (1/LogDP.normalizedJ S W-1) := by
  have hS := fun p hp => hT p (hST hp)
  have hgap := goldbach_reciprocal_gap_bounds M hS hW
  have hroot : 0 ≤ (nu M q : ℝ)/q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hratio : 0 ≤ goldbachDensity M S/goldbachDensity M T := div_nonneg
    (goldbachDensity_pos M (fun p hp => (hS p hp).2)).le
    (goldbachDensity_pos M (fun p hp => (hT p hp).2)).le
  have hratio' : 0 ≤ LogDP.sieveDensity S/LogDP.sieveDensity T := div_nonneg
    (LogDP.sieveDensity_pos (fun p hp => by have := (hS p hp).2; omega)).le
    (LogDP.sieveDensity_pos (fun p hp => by have := (hT p hp).2; omega)).le
  have hrootle : (nu M q : ℝ)/q ≤ 2/q :=
    div_le_div_of_nonneg_right (by exact_mod_cast (nu_bounds M q).2) (Nat.cast_nonneg _)
  refine ⟨mul_nonneg (mul_nonneg hroot hratio) hgap.1, ?_⟩
  exact mul_le_mul
    (mul_le_mul hrootle (goldbachDensity_ratio_le_baseline M hST (fun p hp => (hT p hp).2))
      hratio (by positivity)) hgap.2 hgap.1 (mul_nonneg (by positivity) hratio')

end SelbergCounting
end Goldbach
