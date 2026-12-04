import Goldbach.NormalizedJ

/-! Exact integer rounding for the normalized cofactor correction.
The underlying analytic lower approximations remain explicit hypotheses. -/
noncomputable section
namespace Goldbach
namespace LogDP

def cofactorErrorUnits (s : ℤ) (z : ℕ) : ℤ := FixedPoint.ceilDiv (4*s) ((z : ℤ)-7)

/-- Outward rounding of the normalized budget at any positive integer scale. -/
theorem cofactorErrorUnits_sound {s : ℤ} (hs : 0 < s) {z : ℕ} (hz : 8 ≤ z) :
    4/((z : ℝ)-7) ≤ (cofactorErrorUnits s z : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hzR : (8 : ℤ) ≤ z := by exact_mod_cast hz
  have he := FixedPoint.le_ceilDiv (4*s) (show (0 : ℤ) < (z : ℤ)-7 by omega)
  unfold cofactorErrorUnits
  apply (le_div_iff₀ hsR).mpr
  push_cast at he
  convert he using 1; ring

/-- Integer flooring of a scaled lower endpoint stays below every actual cutoff. -/
theorem scaled_floor_cutoff {s qlo : ℤ} (hs : 0 < s) (hqlo : 0 ≤ qlo)
    {q : ℝ} (hq : (qlo : ℝ) ≤ (s : ℝ)*q) :
    ((qlo/s).toNat : ℝ) ≤ q := by
  have hd : 0 ≤ qlo/s := Int.ediv_nonneg hqlo hs.le
  have he : (((qlo/s).toNat : ℕ) : ℤ) = qlo/s := Int.toNat_of_nonneg hd
  have heR : ((qlo/s).toNat : ℝ) = ((qlo/s : ℤ) : ℝ) := by exact_mod_cast he
  rw [heR]
  have hf := FixedPoint.floorDiv_le qlo hs
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  exact hf.trans ((div_le_iff₀ hsR).mpr (by simpa only [mul_comm] using hq))

theorem scaled_floor_ge_eight {s qlo : ℤ} (hs : 0 < s) (hqlo : 8*s ≤ qlo) :
    8 ≤ (qlo/s).toNat := by
  have hd : (8 : ℤ) ≤ qlo/s := (Int.le_ediv_iff_mul_le hs).mpr hqlo
  simpa using Int.toNat_le_toNat hd

/-- The executable subtraction uses ceil(4*s/(z-7)), never rounded down. -/
theorem rounded_normalized_lower {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {s L : ℤ} (hs : 0 < s) {U W : ℝ} (hU : 0 ≤ U) (hUW : U ≤ W)
    (hL : (L : ℝ)/(s : ℝ) ≤ sieveDensity (P \ B)*unrestrictedIE P B jWeight U) :
    ((L-cofactorErrorUnits s z : ℤ) : ℝ)/(s : ℝ) ≤ normalizedJ (P \ B) W := by
  have hlo := normalized_lower_from_candidate hB hP hz hBz hU hUW hL
  have he := cofactorErrorUnits_sound hs hz
  push_cast
  rw [sub_div]
  linarith

theorem rounded_normalized_inverse {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {s L : ℤ} (hs : 0 < s) {U W : ℝ} (hU : 0 ≤ U) (hUW : U ≤ W)
    (hL : (L : ℝ)/(s : ℝ) ≤ sieveDensity (P \ B)*unrestrictedIE P B jWeight U)
    (hmargin : cofactorErrorUnits s z < L) :
    0 < normalizedJ (P \ B) W ∧
      1/normalizedJ (P \ B) W ≤ (s : ℝ)/((L-cofactorErrorUnits s z : ℤ) : ℝ) := by
  have hlo := rounded_normalized_lower hB hP hz hBz hs hU hUW hL
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hmR : (0 : ℝ) < ((L-cofactorErrorUnits s z : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hmargin
  have hpos := div_pos hmR hsR
  refine ⟨hpos.trans_le hlo, ?_⟩
  have hi := one_div_le_one_div_of_le hpos hlo
  simpa only [one_div_div] using hi

/-- Full bridge from a scaled lower cutoff to the executable integer correction. -/
theorem rounded_candidate_from_scaled_cutoff {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {s qlo L : ℤ} (hs : 0 < s) (hqlo : 8*s ≤ qlo)
    {q U W : ℝ} (hq : (qlo : ℝ) ≤ (s : ℝ)*q) (hBq : ∀ p ∈ B, q ≤ (p : ℝ))
    (hU : 0 ≤ U) (hUW : U ≤ W)
    (hL : (L : ℝ)/(s : ℝ) ≤ sieveDensity (P \ B)*unrestrictedIE P B jWeight U) :
    ((L-cofactorErrorUnits s (qlo/s).toNat : ℤ) : ℝ)/(s : ℝ) ≤ normalizedJ (P \ B) W := by
  have hq0 : 0 ≤ qlo := by omega
  have hzq := scaled_floor_cutoff hs hq0 hq
  apply rounded_normalized_lower hB hP (scaled_floor_ge_eight hs hqlo) _ hs hU hUW hL
  intro p hp
  exact_mod_cast hzq.trans (hBq p hp)

/-- A maximum of independently justified lower candidates is still a lower bound. -/
theorem lower_candidates_max {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (L : ι → ℝ) {X : ℝ} (hL : ∀ i ∈ S, L i ≤ X) : S.sup' hne L ≤ X :=
  Finset.sup'_le hne L hL

theorem lower_candidate_clamp {X L : ℝ} (hX : 0 ≤ X) (hL : L ≤ X) :
    min 1 (max 0 L) ≤ X := (min_le_right _ _).trans (max_le hX hL)

end LogDP
end Goldbach
