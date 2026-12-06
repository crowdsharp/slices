import BrunTitchmarsh.RealProgressionSieve

/-! Exact totient normalization and an analytic substitution interface for progressions. -/
namespace BrunTitchmarsh

theorem progressionModulus_density {k : ℕ} (hk : 0 < k) :
    density (progressionModulus k) = density k * density (progressionWheel k) := by
  rw [progressionModulus_eq]
  simp only [density_eq_totient, Nat.totient_mul (progressionWheel_coprime hk).symm,
    Nat.cast_mul]
  ring

noncomputable def progressionNormalizedJ (k : ℕ) (W : ℝ) : ℝ :=
  jSum (progressionModulus k) W / density (progressionModulus k)

noncomputable def progressionNormalizedUpsilon (k : ℕ) (W : ℝ) : ℝ :=
  upsilonSum (progressionModulus k) W / density (progressionModulus k)

theorem progressionNormalizedJ_pos {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 1 ≤ W) :
    0 < progressionNormalizedJ k W :=
  div_pos (jSum_pos hW) (density_pos (progressionModulus_pos hk))

theorem progressionNormalizedUpsilon_nonneg {k : ℕ} (hk : 0 < k) (W : ℝ) :
    0 ≤ progressionNormalizedUpsilon k W :=
  div_nonneg (upsilonSum_nonneg _ _) (density_pos (progressionModulus_pos hk)).le

theorem progression_normalized_ratio {k : ℕ} (hk : 0 < k) (W : ℝ) :
    progressionNormalizedUpsilon k W / progressionNormalizedJ k W =
      upsilonSum (progressionModulus k) W / jSum (progressionModulus k) W := by
  unfold progressionNormalizedUpsilon progressionNormalizedJ
  exact div_div_div_cancel_right₀ (density_pos (progressionModulus_pos hk)).ne' _ _

theorem progression_normalized_main_term {k : ℕ} (hk : 0 < k) (W y : ℝ) :
    (density (progressionWheel k)*y/k)/jSum (progressionModulus k) W =
      y/((k.totient : ℝ)*progressionNormalizedJ k W) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ht : (k.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hk).ne'
  have hq := (density_pos (progressionWheel_pos k)).ne'
  unfold progressionNormalizedJ
  rw [progressionModulus_density hk, density_eq_totient k]
  field_simp [hk0,ht,hq] <;> ring_nf <;> simp [mul_assoc,ht]

theorem progressionPrimeCount_normalized_selberg {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 7 ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤ y/((k.totient : ℝ)*progressionNormalizedJ k W) +
      wheelRhoReal (progressionWheel k)*
        (progressionNormalizedUpsilon k W/progressionNormalizedJ k W)^2 +
      progressionPrimeCount k a x (max x (min (x+y) W)-x) := by
  rw [progression_normalized_ratio hk, ← progression_normalized_main_term hk]
  exact progressionPrimeCount_selberg_real hk hW a hx hy

theorem progressionPrimeCount_normalized_of_level_le_origin {k : ℕ} (hk : 0 < k)
    {W : ℝ} (hW : 7 ≤ W) (a : ℤ) {x y : ℝ} (hx : W ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤ y/((k.totient : ℝ)*progressionNormalizedJ k W) +
      wheelRhoReal (progressionWheel k)*
        (progressionNormalizedUpsilon k W/progressionNormalizedJ k W)^2 := by
  rw [progression_normalized_ratio hk, ← progression_normalized_main_term hk]
  exact progressionPrimeCount_selberg_real_of_level_le_origin hk hW a hx hy

theorem progressionPrimeCount_analytic_transfer {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 7 ≤ W)
    (a : ℤ) {x y L U : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L)
    (hJ : L ≤ progressionNormalizedJ k W) (hU : progressionNormalizedUpsilon k W ≤ U) :
    progressionPrimeCount k a x y ≤ y/((k.totient : ℝ)*L) +
      wheelRhoReal (progressionWheel k)*(U/L)^2 +
      progressionPrimeCount k a x (max x (min (x+y) W)-x) := by
  have ht : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hj := progressionNormalizedJ_pos hk (by linarith : 1 ≤ W)
  have hu := progressionNormalizedUpsilon_nonneg hk W
  have hr : progressionNormalizedUpsilon k W/progressionNormalizedJ k W ≤ U/L :=
    div_le_div₀ (hu.trans hU) hU hL hJ
  have hr0 : 0 ≤ progressionNormalizedUpsilon k W/progressionNormalizedJ k W := div_nonneg hu hj.le
  have hs : (progressionNormalizedUpsilon k W/progressionNormalizedJ k W)^2 ≤ (U/L)^2 := by
    nlinarith
  apply (progressionPrimeCount_normalized_selberg hk hW a hx hy).trans
  apply add_le_add_left
  apply add_le_add
  · exact div_le_div_of_nonneg_left hy (mul_pos ht hL) (mul_le_mul_of_nonneg_left hJ ht.le)
  · exact mul_le_mul_of_nonneg_left hs (wheelRhoReal_pos (progressionWheel_pos k)).le

theorem progressionPrimeCount_analytic_transfer_of_level_le_origin {k : ℕ} (hk : 0 < k)
    {W : ℝ} (hW : 7 ≤ W) (a : ℤ) {x y L U : ℝ} (hx : W ≤ x) (hy : 0 ≤ y)
    (hL : 0 < L) (hJ : L ≤ progressionNormalizedJ k W)
    (hU : progressionNormalizedUpsilon k W ≤ U) :
    progressionPrimeCount k a x y ≤ y/((k.totient : ℝ)*L) +
      wheelRhoReal (progressionWheel k)*(U/L)^2 := by
  have h := progressionPrimeCount_analytic_transfer hk hW a (by linarith : 0 ≤ x) hy hL hJ hU
  have he : progressionPrimeCount k a x (max x (min (x+y) W)-x) = 0 := by
    unfold progressionPrimeCount
    rw [← progressionPrimeInterval_small_real, progressionPrimeInterval_small_empty k a x y hx]
    simp
  simpa only [he,add_zero] using h

theorem progressionPrimeCount_one (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount 1 a x y = intervalPrimeCount x y := by
  rw [progressionPrimeCount_eq_sub 1 a hx hy, progressionPrimeCounting_one,
    progressionPrimeCounting_one]
  rfl

theorem progressionNormalizedJ_one (W : ℝ) : progressionNormalizedJ 1 W = normalizedJ W := by
  have hm : progressionModulus 1 = 210 := by norm_num [progressionModulus]
  unfold progressionNormalizedJ normalizedJ
  rw [hm, density_210]
  ring

theorem progressionNormalizedUpsilon_one (W : ℝ) :
    progressionNormalizedUpsilon 1 W = normalizedUpsilon W := by
  have hm : progressionModulus 1 = 210 := by norm_num [progressionModulus]
  unfold progressionNormalizedUpsilon normalizedUpsilon
  rw [hm, density_210]
  ring

end BrunTitchmarsh
