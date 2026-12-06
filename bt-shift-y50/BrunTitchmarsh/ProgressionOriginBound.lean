import BrunTitchmarsh.ProgressionAsymptoticParameters

/-! Uniform control of the small-prime correction and a scaled Selberg envelope. -/
namespace BrunTitchmarsh
open Finset

theorem progression_small_prime_count_le_level (k : ℕ) (a : ℤ) (x y : ℝ) {W : ℝ}
    (hW : 0 ≤ W) : progressionPrimeCount k a x (max x (min (x+y) W)-x) ≤ W := by
  have hs : (progressionPrimeInterval k a x y).filter (fun p : ℕ => (p : ℝ) ≤ W) ⊆
      Icc 1 ⌊W⌋₊ := by
    intro p hp
    obtain ⟨hp,hpW⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_progressionPrimeInterval.mp hp).1.one_le,Nat.le_floor hpW⟩
  have hc := card_le_card hs
  rw [progressionPrimeInterval_small_real] at hc
  have hn : (progressionPrimeInterval k a x (max x (min (x+y) W)-x)).card ≤ ⌊W⌋₊ := by
    simpa using hc
  have hr : progressionPrimeCount k a x (max x (min (x+y) W)-x) ≤ (⌊W⌋₊ : ℝ) := by
    unfold progressionPrimeCount
    exact_mod_cast hn
  exact hr.trans (Nat.floor_le hW)

theorem progressionPrimeCount_selberg_with_origin_cost {k : ℕ} (hk : 0 < k) {W : ℝ}
    (hW : 7 ≤ W) (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤ y/((k.totient : ℝ)*progressionNormalizedJ k W) +
      wheelRhoReal (progressionWheel k)*
        (progressionNormalizedUpsilon k W/progressionNormalizedJ k W)^2 + W :=
  (progressionPrimeCount_normalized_selberg hk hW a hx hy).trans
    (add_le_add_right (progression_small_prime_count_le_level k a x y (by linarith)) _)

theorem progression_scaled_main_term {k : ℕ} (hk : 0 < k) (Y J : ℝ) :
    density k * ((k : ℝ)*Y/((k.totient : ℝ)*J)) = Y/J := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ht : (k.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk).ne'
  rw [density_eq_totient]
  by_cases hJ : J = 0
  · simp [hJ]
  · field_simp [hk0,ht,hJ] <;> ring

theorem progressionPrimeCount_scaled_selberg {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 7 ≤ W)
    (a : ℤ) {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) :
    density k * progressionPrimeCount k a x ((k : ℝ)*Y) ≤
      Y/progressionNormalizedJ k W + wheelRhoReal (progressionWheel k)*
        (progressionNormalizedUpsilon k W/progressionNormalizedJ k W)^2 + W := by
  have h := mul_le_mul_of_nonneg_left
    (progressionPrimeCount_selberg_with_origin_cost hk hW a hx (mul_nonneg (Nat.cast_nonneg k) hY))
    (density_nonneg k)
  rw [mul_add,mul_add,progression_scaled_main_term hk] at h
  apply h.trans
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_of_le_one_left
      (mul_nonneg (wheelRhoReal_pos (progressionWheel_pos k)).le (sq_nonneg _)) (density_le_one k)
  · exact mul_le_of_le_one_left (by linarith : 0 ≤ W) (density_le_one k)

end BrunTitchmarsh
