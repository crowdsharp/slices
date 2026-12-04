import TwinJacobsthal.Pass127MeshDensity

namespace TwinJacobsthal.Pass127
open scoped BigOperators
open Pass126 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

def densityBinMass (z a b : ℝ) : ℝ :=
  ∑ p ∈ primeBin a b, (2 / (p : ℝ)) * (sieveV (p : ℝ) / sieveV z)

def densityLoss (z : ℝ) (i j : ℕ) (err : ℕ → ℕ) (boundary : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (j - i), (err (i + k) : ℝ) *
    densityBinMass z (meshCut z i (i + k + 1)) (meshCut z i (i + k))) +
      (boundary : ℝ) * (sieveV (meshCut z i j) / sieveV z)

theorem densityBinMass_nonneg (z a b : ℝ) : 0 ≤ densityBinMass z a b := by
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (by positivity) (div_nonneg (sieveV_pos _).le (sieveV_pos _).le)

theorem densityLoss_nonneg (z : ℝ) (i j : ℕ) (err : ℕ → ℕ) (boundary : ℕ) :
    0 ≤ densityLoss z i j err boundary := by
  unfold densityLoss
  exact add_nonneg (Finset.sum_nonneg (fun k hk => mul_nonneg (Nat.cast_nonneg _)
    (densityBinMass_nonneg _ _ _)))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sieveV_pos _).le (sieveV_pos _).le))

theorem density_loss_le_weighted {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    (i j : ℕ) (hi : 2048 ≤ i) (hij : i < j) (hju : j ≤ 32768)
    (w err : ℕ → ℕ) (boundary : ℕ)
    (hw : ∀ k < j - i, w (i + k) = (i + k + 1)^2 * err (i + k)) :
    (i : ℝ)^2 * densityLoss z i j err boundary ≤ (125001 / 125000 : ℝ) *
      ((∑ k ∈ Finset.range (j - i), (w (i + k) : ℝ) *
        primeBinMass (meshCut z i (i + k + 1)) (meshCut z i (i + k))) +
        (j : ℝ)^2 * boundary) := by
  have hs : (∑ k ∈ Finset.range (j - i), (i : ℝ)^2 * ((err (i + k) : ℝ) *
      densityBinMass z (meshCut z i (i + k + 1)) (meshCut z i (i + k)))) ≤
      (125001 / 125000 : ℝ) * (∑ k ∈ Finset.range (j - i), (w (i + k) : ℝ) *
        primeBinMass (meshCut z i (i + k + 1)) (meshCut z i (i + k))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h := density_prime_bin hz hlog hi (show 0 < i + k by omega) (show i + k + 1 ≤ 32768 by omega)
    have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (err (i + k)) : (0 : ℝ) ≤ err (i + k))
    rw [hw k hk']
    simp only [Nat.cast_mul, Nat.cast_pow] at ⊢
    convert hm using 1 <;> dsimp only [densityBinMass] <;> ring
  have hb := mul_le_mul_of_nonneg_left
    (density_mesh_coefficient hz hlog hi (show 0 < j by omega) hju (le_refl (meshCut z i j)))
    (Nat.cast_nonneg boundary : (0 : ℝ) ≤ boundary)
  unfold densityLoss
  rw [mul_add, Finset.mul_sum]
  nlinarith only [hs, hb]

/-- The factor reserved in roundedCost absorbs the actual sieve-density ratio. -/
theorem density_cost_transfer {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    (i j : ℕ) (hi : 2048 ≤ i) (hij : i < j) (hju : j ≤ 32768)
    (w mass variation err : ℕ → ℕ) (boundary : ℕ)
    (hp : ∀ k < j - i, prefixStep w mass variation (i + k) = true)
    (hw : ∀ k < j - i, w (i + k) = (i + k + 1)^2 * err (i + k)) :
    densityLoss z i j err boundary ≤ roundedCost w mass variation i j boundary := by
  have hs := density_loss_le_weighted hz hlog i j hi hij hju w err boundary hw
  let n := j - i - 1
  have hn : i + n + 1 = j := by dsimp [n]; omega
  have hlen : n + 1 = j - i := by dsimp [n]; omega
  have hc := mesh_prime_weighted_cost_scaled_large w mass variation i n boundary i
    (by omega) hi (by omega) (by simpa only [hlen] using hp) hz (by linarith : 3328016 ≤ Real.log z)
  rw [hn, hlen] at hc
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  apply (mul_le_mul_left (sq_pos_of_pos hi0)).mp
  nlinarith only [hs, hc]

end
end TwinJacobsthal.Pass127
