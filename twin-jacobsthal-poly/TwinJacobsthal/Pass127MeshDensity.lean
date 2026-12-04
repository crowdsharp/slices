import TwinJacobsthal.Pass127DensityRatio
import TwinJacobsthal.Pass126PrimeMeshTransfer

namespace TwinJacobsthal.Pass127
open scoped BigOperators
open Pass126
noncomputable section
set_option maxHeartbeats 3000000

theorem meshCut_large_of_height {z L : ℝ} (hz : 1 < z) (hL : 0 ≤ L)
    (hlog : 16 * (L + 1) ≤ Real.log z)
    {i j : ℕ} (hi : 2048 ≤ i) (hj : 0 < j) (hju : j ≤ 32768) :
    Real.exp L + 1 ≤ meshCut z i j := by
  have hir : (2048 : ℝ) ≤ i := by exact_mod_cast hi
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hjur : (j : ℝ) ≤ 32768 := by exact_mod_cast hju
  have hp : L + 1 ≤ (i : ℝ) / (j : ℝ) * Real.log z := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hjr).mpr
    have hm := mul_le_mul_of_nonneg_right hir (Real.log_pos hz).le
    have hn := mul_le_mul_of_nonneg_right hjur (show 0 ≤ L + 1 by linarith)
    nlinarith only [hm, hn, hlog]
  have hc : Real.exp (L + 1) ≤ meshCut z i j := by
    have h := Real.exp_le_exp.mpr hp
    simpa only [meshCut, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < z),
      mul_comm (Real.log z)] using h
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 : ℝ)) (Real.exp_pos L).le
  rw [← Real.exp_add] at he
  norm_num at he
  have hbase := Real.one_le_exp hL
  linarith

theorem mesh_density_cutoff_large {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i j : ℕ} (hi : 2048 ≤ i) (hj : 0 < j) (hju : j ≤ 32768) :
    Real.exp 600000 + 1 ≤ meshCut z i j :=
  meshCut_large_of_height hz (by norm_num) (by norm_num; exact hlog) hi hj hju

theorem outer_density_cutoff_large {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z) :
    Real.exp 600000 + 1 ≤ z := by
  have h := mesh_density_cutoff_large hz hlog (i := 2048) (j := 2048)
    (by decide) (by decide) (by decide)
  norm_num [meshCut] at h
  exact h

/-- A point above a mesh boundary has the required logarithmic scale. -/
theorem log_scale_above_mesh {z x : ℝ} (hz : 1 < z) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hx : meshCut z i j ≤ x) :
    0 < Real.log x ∧ (i : ℝ) * Real.log z ≤ (j : ℝ) * Real.log x := by
  have hcut := meshCut_pos (by linarith : 0 < z) i j
  have h := Real.log_le_log hcut hx
  rw [meshCut, Real.log_rpow (by linarith : 0 < z)] at h
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hsc : (i : ℝ) * Real.log z ≤ (j : ℝ) * Real.log x := by
    rw [div_mul_eq_mul_div] at h
    have hmul := (div_le_iff₀ hj0).mp h
    simpa only [mul_comm (Real.log x)] using hmul
  have hl : 0 < Real.log x := by
    have := mul_pos hi0 (Real.log_pos hz)
    nlinarith only [hsc, this, hj0]
  exact ⟨hl, hsc⟩

theorem density_mesh_coefficient {z x : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i j : ℕ} (hi : 2048 ≤ i) (hj : 0 < j) (hju : j ≤ 32768)
    (hx : meshCut z i j ≤ x) :
    (i : ℝ)^2 * (sieveV x / sieveV z) ≤ (125001 / 125000 : ℝ) * (j : ℝ)^2 := by
  have hl := log_scale_above_mesh hz (by omega : 0 < i) hj hx
  have hr := density_ratio_large ((mesh_density_cutoff_large hz hlog hi hj hju).trans hx)
    (outer_density_cutoff_large hz hlog)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hs := pow_le_pow_left₀ (mul_nonneg hi0 (Real.log_pos hz).le) hl.2 2
  have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg (i : ℝ))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl.1)
  have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log x))
  have he : ((i : ℝ)^2 * ((125001 / 125000 : ℝ) * (Real.log z / Real.log x)^2)) *
      (Real.log x)^2 = (125001 / 125000 : ℝ) * ((i : ℝ) * Real.log z)^2 := by
    field_simp [hl.1.ne']
    <;> ring
  rw [he] at hh
  have ht := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 125001 / 125000)
  nlinarith only [hh, ht]

/-- Density-weighted reciprocal-prime sums in one exact half-open bin. -/
theorem density_prime_bin {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k : ℕ} (hi : 2048 ≤ i) (hk : 0 < k) (hku : k + 1 ≤ 32768) :
    (i : ℝ)^2 * (∑ p ∈ primeBin (meshCut z i (k + 1)) (meshCut z i k),
      (2 / (p : ℝ)) * (sieveV (p : ℝ) / sieveV z)) ≤
      (125001 / 125000 : ℝ) * (k + 1 : ℕ)^2 *
        primeBinMass (meshCut z i (k + 1)) (meshCut z i k) := by
  rw [Finset.mul_sum, primeBinMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hmem := mem_primeBin.mp hp
  have h := density_mesh_coefficient hz hlog hi (show 0 < k + 1 by omega) hku hmem.2.1
  have hm := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ))
  convert hm using 1 <;> ring

end
end TwinJacobsthal.Pass127
