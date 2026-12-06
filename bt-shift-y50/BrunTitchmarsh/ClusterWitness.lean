import BrunTitchmarsh.AsymptoticPrimeBound210

/-! Left endpoint perturbations give exact finite-cluster witnesses.
Their effective shifts use max(1,P), as in the manuscript's infimum. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def primeEffectiveShift (x y : ℝ) : ℝ :=
  2 * y / max 1 (intervalPrimeCount x y) - Real.log y

noncomputable def clusterEpsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
noncomputable def clusterOrigin (a : ℕ) (n : ℕ) : ℝ := a - clusterEpsilon n
noncomputable def clusterLength (a b : ℕ) (n : ℕ) : ℝ := (b : ℝ) - a + clusterEpsilon n
def primeClusterCount (a b : ℕ) : ℕ := Nat.primeCounting b - Nat.primeCounting (a - 1)

theorem clusterEpsilon_pos (n : ℕ) : 0 < clusterEpsilon n := by unfold clusterEpsilon; positivity

theorem clusterEpsilon_le_one (n : ℕ) : clusterEpsilon n ≤ 1 := by
  unfold clusterEpsilon
  apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem tendsto_clusterEpsilon : Tendsto clusterEpsilon atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_clusterOrigin (a : ℕ) : Tendsto (clusterOrigin a) atTop (𝓝 (a : ℝ)) := by
  unfold clusterOrigin
  simpa only [sub_zero] using (tendsto_const_nhds (x := (a : ℝ))).sub tendsto_clusterEpsilon

theorem tendsto_clusterLength (a b : ℕ) :
    Tendsto (clusterLength a b) atTop (𝓝 ((b : ℝ) - a)) := by
  unfold clusterLength
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (b : ℝ) - a)).add tendsto_clusterEpsilon

theorem floor_left_perturbation {a : ℕ} (ha : 1 ≤ a) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ⌊(a : ℝ) - ε⌋₊ = a - 1 := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [Nat.floor_eq_iff (by linarith : 0 ≤ (a : ℝ) - ε)]
  rw [Nat.cast_sub ha]
  norm_num
  constructor <;> linarith

theorem intervalPrimeCount_cluster (a b : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    intervalPrimeCount (clusterOrigin a n) (clusterLength a b n) = primeClusterCount a b := by
  unfold intervalPrimeCount clusterOrigin clusterLength primeClusterCount
  rw [show (a : ℝ) - clusterEpsilon n + ((b : ℝ) - a + clusterEpsilon n) = b by ring,
    Nat.floor_natCast, floor_left_perturbation ha (clusterEpsilon_pos n) (clusterEpsilon_le_one n)]

theorem clusterOrigin_pos {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : 0 < clusterOrigin a n := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hε := clusterEpsilon_le_one n
  unfold clusterOrigin
  linarith

theorem clusterLength_gt_one {a b : ℕ} (hab : a < b) (n : ℕ) :
    1 < clusterLength a b n := by
  have habR : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hε := clusterEpsilon_pos n
  unfold clusterLength
  linarith

theorem tendsto_cluster_effectiveShift {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hc : 1 ≤ primeClusterCount a b) :
    Tendsto (fun n => primeEffectiveShift (clusterOrigin a n) (clusterLength a b n)) atTop
      (𝓝 (2 * ((b : ℝ) - a) / primeClusterCount a b - Real.log ((b : ℝ) - a))) := by
  have hd : (b : ℝ) - a ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have h := ((tendsto_clusterLength a b).const_mul 2).div_const (primeClusterCount a b)
  have ht := h.sub ((tendsto_clusterLength a b).log hd)
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [primeEffectiveShift]
  rw [intervalPrimeCount_cluster a b ha n, max_eq_right (by exact_mod_cast hc)]

theorem primeBound_lt_count_of_effectiveShift_lt {x y C : ℝ}
    (hP : 1 ≤ intervalPrimeCount x y) (hD : 0 < Real.log y + C)
    (hC : primeEffectiveShift x y < C) :
    2 * y / (Real.log y + C) < intervalPrimeCount x y := by
  unfold primeEffectiveShift at hC
  rw [max_eq_right hP] at hC
  have hp : 0 < intervalPrimeCount x y := by linarith
  have he := (div_lt_iff₀ hp).mp (show 2 * y / intervalPrimeCount x y < Real.log y + C by linarith)
  apply (div_lt_iff₀ hD).mpr
  nlinarith

end BrunTitchmarsh
