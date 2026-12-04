import Goldbach.V61MidpointGeometry

noncomputable section
namespace Goldbach.MidpointSift

/-- Number of consecutive mod-six positions in the full centered window. -/
def centeredLength (n : ℕ) (θ : ℝ) : ℕ := ⌊((n : ℝ) ^ θ - 15) / 6⌋₊

theorem centered_window_parameters {n : ℕ} {θ : ℝ} (hn : 1 ≤ n) (hθ : θ ≤ 1)
    (hwidth : 15 ≤ (n : ℝ) ^ θ) :
    let Y := ⌊(n : ℝ) ^ θ / 2⌋₊
    Y ≤ n / 2 ∧ ((2 * Y : ℕ) : ℝ) ≤ (n : ℝ) ^ θ ∧
      6 * centeredLength n θ + 13 ≤ 2 * Y := by
  let x := (n : ℝ) ^ θ
  let Y := ⌊x / 2⌋₊
  have hY := midpoint_power_width hn hθ
  have hfloor : (centeredLength n θ : ℝ) ≤ (x - 15) / 6 := by
    apply Nat.floor_le
    linarith only [hwidth]
  have hrounded : x / 2 < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : (6 : ℝ) * centeredLength n θ + 13 ≤ (2 : ℝ) * Y := by
    linarith only [hfloor, hrounded]
  exact ⟨hY.1, hY.2.1, by exact_mod_cast hb⟩

/-- The full centered interval uses both sides of the midpoint. Every index
has the same admissible mod-six residue and the required separation. -/
theorem centered_progression {n Y L i : ℕ} (he : Even n) (hY : Y ≤ n / 2)
    (hL : 6 * L + 13 ≤ 2 * Y) (hi : i < L) :
    let a := 6 * i + midpointStart n Y
    let b := n - a
    1 < a ∧ 1 < b ∧ a + b = n ∧
      |(a : ℝ) - (b : ℝ)| ≤ (2 * Y : ℕ) ∧ (a * b).Coprime 6 := by
  let a := 6 * i + midpointStart n Y
  let b := n - a
  change 1 < a ∧ 1 < b ∧ a + b = n ∧
    |(a : ℝ) - (b : ℝ)| ≤ (2 * Y : ℕ) ∧ (a * b).Coprime 6
  have he2 : n % 2 = 0 := by
    have := even_iff_two_dvd.mp he
    omega
  have hR : 1 ≤ evenRho n ∧ evenRho n ≤ 5 := by
    unfold evenRho
    split <;> omega
  have ha : 1 < a := by dsimp [a, midpointStart]; omega
  have hlo : n / 2 - Y < a := by dsimp [a, midpointStart]; omega
  have hhi : a + 2 < n / 2 + Y := by dsimp [a, midpointStart]; omega
  have hb : 1 < b := by dsimp [b]; omega
  have hsum : a + b = n := by dsimp [b]; omega
  have hleft : b ≤ a + 2 * Y := by omega
  have hright : a ≤ b + 2 * Y := by omega
  have hab : |(a : ℝ) - (b : ℝ)| ≤ (2 * Y : ℕ) := by
    have hl : (b : ℝ) ≤ a + 2 * Y := by exact_mod_cast hleft
    have hr : (a : ℝ) ≤ b + 2 * Y := by exact_mod_cast hright
    push_cast
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩
  have hmod : a % 6 = evenRho n := by dsimp [a, midpointStart]; omega
  have h6A : a.Coprime 6 := by
    apply coprime_six_of_mod
    unfold evenRho at hmod
    split at hmod <;> omega
  have h6B : b.Coprime 6 := by
    apply coprime_six_of_mod
    unfold evenRho at hmod
    split at hmod <;> omega
  exact ⟨ha, hb, hsum, hab, h6A.mul h6B⟩

private theorem root_le_at_bound {x r : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (h : x ≤ r ^ (40 : ℕ)) : x ^ (1 / 40 : ℝ) ≤ r := by
  have hroot := Real.rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1 / 40)
  have hr40 : (r ^ (40 : ℕ)) ^ (1 / 40 : ℝ) = r := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast hr (by decide : (40 : ℕ) ≠ 0)
  simpa only [hr40] using hroot

/-- The uniform margin used to fit the common integer-DP window at exponent 0.975. -/
theorem centered_width_975 {n : ℝ} (hn : 38950080 ≤ n) (hu : n ≤ 10 ^ 12) :
    n + 100000 < 2 * n ^ (39 / 40 : ℝ) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hx : 0 ≤ n ^ (39 / 40 : ℝ) := Real.rpow_nonneg hn0.le _
  have heq : n ^ (1 / 40 : ℝ) * n ^ (39 / 40 : ℝ) = n := by
    rw [← Real.rpow_add hn0]
    norm_num
  by_cases hcut : 50000000 ≤ n
  · have h := root_le_at_bound (r := 1.996) (by norm_num) hn0.le
      (hu.trans (by norm_num))
    have hx' := mul_le_mul_of_nonneg_right h hx
    linarith only [hx', heq, hcut]
  · have h := root_le_at_bound (r := 1.6) (by norm_num) hn0.le
      ((le_of_not_ge hcut).trans (by norm_num))
    have hx' := mul_le_mul_of_nonneg_right h hx
    linarith only [hx', heq, hn]

theorem centered_length_975_ge_common {n : ℕ} (hn : 38950080 ≤ n) (hu : n ≤ 10 ^ 12) :
    (n - 26) / 12 ≤ centeredLength n (39 / 40) := by
  have hw := centered_width_975 (n := n) (by exact_mod_cast hn) (by exact_mod_cast hu)
  have hh : (12 : ℝ) * ((n - 26) / 12 : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast (show 12 * ((n - 26) / 12) ≤ n by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  apply (Nat.le_floor_iff (by linarith only [hw, hn0] :
    0 ≤ ((n : ℝ) ^ (39 / 40 : ℝ) - 15) / 6)).mpr
  linarith only [hw, hh]

end Goldbach.MidpointSift

