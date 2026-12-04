import Goldbach.KernelCertificates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Soundness of the experiment's exponent-aware integer correction rule.
Only the source lower approximation is assumed; its analytic proof is still open. -/
noncomputable section
namespace Goldbach
namespace LogDP

def adjustedCandidateUnits (s : ℤ) (z mt : ℕ) (L : ℤ) : ℤ :=
  if mt < 400 then L else L-cofactorErrorUnits s z

theorem candidate_cutoff_lt_fourth {q : ℝ} (hq : 1 < q) {mt : ℕ} (hmt : mt < 400) :
    q ^ ((mt : ℝ)/100) < q^4 := by
  have hmR : (mt : ℝ) < 400 := by exact_mod_cast hmt
  have he := Real.rpow_lt_rpow_of_exponent_lt hq (show (mt : ℝ)/100 < (4 : ℝ) by linarith)
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using he

/-- The no-subtraction branch is justified by the proved sign below q^4. -/
theorem candidate_lower_below_fourth {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {q : ℝ} (hq : 1 < q) (hBq : ∀ p ∈ B, q ≤ (p : ℝ))
    {mt : ℕ} (hmt : mt < 400) {W L : ℝ} (hUW : q^((mt : ℝ)/100) ≤ W)
    (hL : L ≤ sieveDensity (P \ B)*unrestrictedIE P B jWeight (q^((mt : ℝ)/100))) :
    L ≤ normalizedJ (P \ B) W := by
  have hPB : ∀ p ∈ P \ B, 3 ≤ p := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have he := unrestrictedIE_lower_below_fourth hB
    (fun p hp => le_trans (by norm_num : 1 ≤ 3) (hP p hp)) hq.le hBq
    (candidate_cutoff_lt_fourth hq hmt) (fun p hp => jWeight_nonneg (hP p hp))
  have hlo := hL.trans (mul_le_mul_of_nonneg_left he (sieveDensity_pos hPB).le)
  exact hlo.trans (normalizedJ_mono_cutoff hPB hUW)

/-- Exact rule used by the numerical experiment, for all sufficiently large
scaled lower cutoffs. This is not a proof of the original analytic approximation. -/
theorem adjustedCandidateUnits_sound {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {s qlo L : ℤ} (hs : 0 < s) (hqlo : 8*s ≤ qlo)
    {q W : ℝ} (hq : (qlo : ℝ) ≤ (s : ℝ)*q) (hBq : ∀ p ∈ B, q ≤ (p : ℝ))
    (mt : ℕ) (hUW : q^((mt : ℝ)/100) ≤ W)
    (hL : (L : ℝ)/(s : ℝ) ≤
      sieveDensity (P \ B)*unrestrictedIE P B jWeight (q^((mt : ℝ)/100))) :
    (adjustedCandidateUnits s (qlo/s).toNat mt L : ℝ)/(s : ℝ) ≤ normalizedJ (P \ B) W := by
  have hzq := scaled_floor_cutoff hs (show 0 ≤ qlo by omega) hq
  have hz8 := scaled_floor_ge_eight hs hqlo
  have hz8R : (8 : ℝ) ≤ (qlo/s).toNat := by exact_mod_cast hz8
  have hq1 : 1 < q := by linarith
  unfold adjustedCandidateUnits
  by_cases hmt : mt < 400
  · rw [if_pos hmt]
    exact candidate_lower_below_fourth hB hP hq1 hBq hmt hUW hL
  · rw [if_neg hmt]
    exact rounded_candidate_from_scaled_cutoff hB hP hs hqlo hq hBq
      (Real.rpow_nonneg (by linarith : 0 ≤ q) _) hUW hL

end LogDP
end Goldbach
