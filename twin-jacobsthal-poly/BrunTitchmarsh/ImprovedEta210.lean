import BrunTitchmarsh.AcceleratedGamma
import BrunTitchmarsh.ProgressionAsymptoticBound
import BrunTitchmarsh.AsymptoticPrimeBound210

/-! The imported Oppermann gamma enclosure strengthens numerical eta and
asymptotic certificates without changing any prior finite-range theorem. -/
namespace BrunTitchmarsh
open Filter Topology

theorem selbergEta_210_improved_lower :
    (2644763933085 / 1000000000000 : ℝ) < selbergEta 210 := by
  have hg := euler_gamma_enclosure.1
  have hp := prime_log_sum_lower
  have hw := wheelLogFloor_sum_sound 210
  rw [wheelLogFloor_210] at hw
  norm_num only [Nat.cast_ofNat] at hw
  unfold selbergEta
  linarith

theorem selbergEta_lcm_210_improved_lower {k : ℕ} (hk : 0 < k) :
    (2644763933085 / 1000000000000 : ℝ) < selbergEta (Nat.lcm k 210) :=
  selbergEta_210_improved_lower.trans_le (selbergEta_lcm_210 hk)

theorem jSum_210_improved_lower {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * (Real.log X + 2644763933085 / 1000000000000) -
      (87 / 20 : ℝ) / Real.sqrt X < jSum 210 X := by
  have h := jSum_210_eta_lower hX
  have he := selbergEta_210_improved_lower
  linarith

theorem jSum_210_improved_normalized_lower {X : ℝ} (hX : 1 ≤ X) :
    Real.log X + 2644763933085 / 1000000000000 - (609 / 32 : ℝ) / Real.sqrt X <
      (35 / 8 : ℝ) * jSum 210 X := by
  have h := jSum_210_improved_lower hX
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem selbergAsymptoticShift210_improved_lower :
    (242652786617 / 100000000000 : ℝ) < selbergAsymptoticShift210 := by
  have hb := selbergB210_bounds
  have hl : Real.log (2 * selbergB210) ≤ (1863 / 1000 : ℝ) :=
    (Real.log_le_log (by linarith : 0 < 2 * selbergB210)
      (by linarith : 2 * selbergB210 ≤ 3221 / 500)).trans log_6442_upper
  have he := selbergEta_210_improved_lower
  unfold selbergAsymptoticShift210
  linarith

theorem progressionAsymptoticShift_improved_lower {k : ℕ} (hk : 0 < k) :
    (242652786617 / 100000000000 : ℝ) < progressionAsymptoticShift k :=
  selbergAsymptoticShift210_improved_lower.trans_le (progressionAsymptoticShift_ge_base hk)

theorem exists_uniform_primeCounting_threshold_24265 :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ x : ℝ,
      intervalPrimeCount x y < 2 * y / (Real.log y + 4853 / 2000) := by
  apply exists_uniform_primeCounting_threshold210
  have h := selbergAsymptoticShift210_improved_lower
  linarith

theorem exists_uniform_progression_threshold_24265 {k : ℕ} (hk : 0 < k) :
    ∃ Y : ℝ, (k : ℝ) ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ a : ℤ, ∀ x : ℝ, 0 ≤ x →
      progressionPrimeCount k a x y < 2 * y / ((k.totient : ℝ) * (Real.log (y/k) + 4853 / 2000)) := by
  apply exists_uniform_progression_threshold hk
  have h := progressionAsymptoticShift_improved_lower hk
  linarith

end BrunTitchmarsh
