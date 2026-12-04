import Goldbach.Wheel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Goldbach
namespace MidpointSift

/-- First mod-six candidate strictly above n/2 - Y. -/
def midpointStart (n Y : ℕ) : ℕ :=
  6 * ((n / 2 - Y) / 6 + 1) + evenRho n

/-- Length of a mod-six progression contained in the lower half of the window. -/
def midpointLength (Y : ℕ) : ℕ := Y / 6 - 2

theorem midpointLength_bound (Y : ℕ) : Y ≤ 6 * midpointLength Y + 17 := by
  unfold midpointLength
  omega

theorem midpoint_progression {n Y i : ℕ} (he : Even n) (hY : Y ≤ n / 2)
    (hi : i < midpointLength Y) :
    let a := 6*i + midpointStart n Y
    let b := n-a
    1 < a ∧ 1 < b ∧ a ≤ b ∧ a+b=n ∧ b-a ≤ 2*Y ∧ (a*b).Coprime 6 := by
  let a := 6*i + midpointStart n Y
  let b := n-a
  change 1 < a ∧ 1 < b ∧ a ≤ b ∧ a+b=n ∧ b-a ≤ 2*Y ∧ (a*b).Coprime 6
  have he2 : n % 2 = 0 := by
    have := even_iff_two_dvd.mp he
    omega
  have hR : 1 ≤ evenRho n ∧ evenRho n ≤ 5 := by
    unfold evenRho
    split <;> omega
  have ha : 1 < a := by dsimp [a, midpointStart]; omega
  have hleft : n / 2 - Y < a := by dsimp [a, midpointStart]; omega
  have htop : a < n / 2 := by
    dsimp [a, midpointStart]
    unfold midpointLength at hi
    omega
  have hsum : a + b = n := by dsimp [b]; omega
  have hb : 1 < b := by omega
  have horder : a ≤ b := by omega
  have hgap : b-a ≤ 2*Y := by omega
  have hmodA : a % 6 = evenRho n := by
    dsimp [a, midpointStart]
    omega
  have h6A : a.Coprime 6 := by
    apply coprime_six_of_mod
    unfold evenRho at hmodA
    split at hmodA <;> omega
  have h6B : b.Coprime 6 := by
    apply coprime_six_of_mod
    unfold evenRho at hmodA
    split at hmodA <;> omega
  exact ⟨ha, hb, horder, hsum, hgap, h6A.mul h6B⟩

/-- The chosen progression maps its indices injectively to lower summands. -/
theorem midpoint_index_injective (n Y : ℕ) :
    Function.Injective (fun i : ℕ => 6*i + midpointStart n Y) := by
  intro i j he
  change 6*i + midpointStart n Y = 6*j + midpointStart n Y at he
  omega

/-- Integer rounding preserves the desired window and loses at most 36 in the length bound. -/
theorem midpoint_power_width {n : ℕ} {θ : ℝ} (hn : 1 ≤ n) (hθ : θ ≤ 1) :
    let Y := ⌊(n : ℝ)^θ / 2⌋₊
    Y ≤ n / 2 ∧
      ((2*Y : ℕ) : ℝ) ≤ (n : ℝ)^θ ∧
      (n : ℝ)^θ < 12*(midpointLength Y : ℝ)+36 := by
  let X := (n : ℝ)^θ
  let Y := ⌊X/2⌋₊
  change Y ≤ n / 2 ∧ ((2*Y : ℕ) : ℝ) ≤ X ∧ X < 12*(midpointLength Y : ℝ)+36
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hXn : X ≤ (n : ℝ) := by
    dsimp [X]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn) hθ
  have hY : (Y : ℝ) ≤ X/2 := Nat.floor_le (by positivity)
  have hY' : X/2 < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hYn : 2*Y ≤ n := by
    exact_mod_cast (show (2 : ℝ) * Y ≤ (n : ℝ) by linarith only [hY, hXn])
  have hL : (Y : ℝ) ≤ 6*(midpointLength Y : ℝ)+17 := by
    exact_mod_cast midpointLength_bound Y
  refine ⟨by omega, ?_, by linarith only [hY', hL]⟩
  push_cast
  linarith only [hY]

theorem midpoint_progression_inWindow {n Y i : ℕ} {θ : ℝ}
    (he : Even n) (hY : Y ≤ n / 2) (hi : i < midpointLength Y)
    (hpow : ((2*Y : ℕ) : ℝ) ≤ (n : ℝ)^θ) :
    |((6*i + midpointStart n Y : ℕ) : ℝ) - ((n-(6*i+midpointStart n Y) : ℕ) : ℝ)| ≤
      (n : ℝ)^θ := by
  obtain ⟨_, _, hab, _, hgap, _⟩ := midpoint_progression he hY hi
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab)), neg_sub, ← Nat.cast_sub hab]
  exact (by exact_mod_cast hgap : ((n-(6*i+midpointStart n Y) - (6*i+midpointStart n Y) : ℕ) : ℝ)
    ≤ ((2*Y : ℕ) : ℝ)).trans hpow

end MidpointSift
end Goldbach
