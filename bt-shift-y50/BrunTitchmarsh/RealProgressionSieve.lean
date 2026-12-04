import BrunTitchmarsh.ProgressionPrimeSieve
import BrunTitchmarsh.RealLevelSieve

/-! The manuscript's actual prime-counting inequality at every real sieve level W >= 7. -/
namespace BrunTitchmarsh
open Finset

theorem progressionPrimeCount_selberg_real {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 7 ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤
      (density (progressionWheel k)*y/k)/jSum (progressionModulus k) W +
        wheelRhoReal (progressionWheel k)*
          (upsilonSum (progressionModulus k) W/jSum (progressionModulus k) W)^2 +
        progressionPrimeCount k a x (max x (min (x+y) W)-x) := by
  have hW0 : 0 ≤ W := by linarith
  have hn : 7 ≤ ⌊W⌋₊ := (Nat.le_floor_iff hW0).mpr (by exact_mod_cast hW)
  have h := progressionPrimeCount_wheel_bound hk hn a hx hy
  rw [progressionPrimeInterval_small_floor k a x y hW0] at h
  exact h

theorem progressionPrimeCount_selberg_real_of_level_le_origin {k : ℕ} (hk : 0 < k)
    {W : ℝ} (hW : 7 ≤ W) (a : ℤ) {x y : ℝ} (hx : W ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤
      (density (progressionWheel k)*y/k)/jSum (progressionModulus k) W +
        wheelRhoReal (progressionWheel k)*
          (upsilonSum (progressionModulus k) W/jSum (progressionModulus k) W)^2 := by
  have h := progressionPrimeCount_selberg_real hk hW a (by linarith : 0 ≤ x) hy
  have he : progressionPrimeCount k a x (max x (min (x+y) W)-x) = 0 := by
    unfold progressionPrimeCount
    rw [← progressionPrimeInterval_small_real, progressionPrimeInterval_small_empty k a x y hx]
    simp
  simpa only [he,add_zero] using h

/-- Equation (ap-general), under weaker origin and length hypotheses than in the paper. -/
theorem manuscript_progression_selberg {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 7 ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤
      (density (progressionWheel k)*(y/k))/jSum (progressionModulus k) W +
        wheelRhoReal (progressionWheel k)*
          (upsilonSum (progressionModulus k) W/jSum (progressionModulus k) W)^2 +
        progressionPrimeCount k a x (max x (min (x+y) W)-x) := by
  simpa only [mul_div_assoc] using progressionPrimeCount_selberg_real hk hW a hx hy

theorem progressionPrimeCounting_selberg_real {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 7 ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((progressionPrimeCounting k a ⌊x+y⌋₊ - progressionPrimeCounting k a ⌊x⌋₊ : ℕ) : ℝ) ≤
      (density (progressionWheel k)*y/k)/jSum (progressionModulus k) W +
        wheelRhoReal (progressionWheel k)*
          (upsilonSum (progressionModulus k) W/jSum (progressionModulus k) W)^2 +
        ((progressionPrimeCounting k a ⌊max x (min (x+y) W)⌋₊ -
          progressionPrimeCounting k a ⌊x⌋₊ : ℕ) : ℝ) := by
  have h := progressionPrimeCount_selberg_real hk hW a hx hy
  rw [progressionPrimeCount_eq_sub k a hx hy,
    progressionPrimeCount_eq_sub k a hx (sub_nonneg.mpr (le_max_left _ _))] at h
  simpa only [add_sub_cancel] using h

end BrunTitchmarsh
