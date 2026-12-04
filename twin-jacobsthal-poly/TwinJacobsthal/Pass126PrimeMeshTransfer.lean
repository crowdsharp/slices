import TwinJacobsthal.Pass126MeshPrimeError
import TwinJacobsthal.Pass126RoundedCost
import TwinJacobsthal.Pass102LogMajorant
import TwinJacobsthal.Pass102DPApplication

/-! The stored Abel rows now bound finite reciprocal-prime bin sums.
This is a prime-measure comparison, not yet a signed sieve-candidate or
finite survivor-count theorem for the headline exponent. -/
namespace TwinJacobsthal.Pass126
open scoped BigOperators
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

theorem mesh_prime_weighted_cost (w mass variation : ℕ → ℕ)
    (a n boundary i : ℕ) (ha : 0 < a) (hi : 0 < i) (hend : a + n + 1 ≤ 32768)
    (hp : ∀ k < n + 1, prefixStep w mass variation (a + k) = true)
    {z : ℝ} (hz : 1 < z)
    (he : ∀ k ≤ n + 1,
      |2 * primeReciprocalSum (meshCut z i (a + k)) -
        2 * Real.log (Real.log (meshCut z i (a + k))) -
        2 * Pass100Replay.primeReciprocalSeriesConstant| ≤ 1 / 125000) :
    (∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) *
      primeBinMass (meshCut z i (a + k + 1)) (meshCut z i (a + k))) +
        (a + n + 1 : ℕ)^2 * (boundary : ℝ) ≤
      (a : ℝ)^2 * roundedCost w mass variation a (a + n + 1) boundary := by
  have hh := weighted_cost_transfer w mass variation a n boundary ha hend hp
    (fun k => -(2 * primeReciprocalSum (meshCut z i (a + k))))
    (fun k => -(2 * Real.log (Real.log (meshCut z i (a + k)))))
    (-(2 * Pass100Replay.primeReciprocalSeriesConstant))
    (by
      intro k hk
      convert he k hk using 1
      rw [show -(2 * primeReciprocalSum (meshCut z i (a + k))) -
          -(2 * Real.log (Real.log (meshCut z i (a + k)))) -
          -(2 * Pass100Replay.primeReciprocalSeriesConstant) =
          -(2 * primeReciprocalSum (meshCut z i (a + k)) -
            2 * Real.log (Real.log (meshCut z i (a + k))) -
            2 * Pass100Replay.primeReciprocalSeriesConstant) by ring, abs_neg])
    (by
      intro k hk
      have hl := meshCut_log_step hz hi (show 0 < a + k by omega)
      have hs := real_log_step (show 0 < a + k by omega) (show a + k < 32768 by omega)
      dsimp only
      simp only [H, Nat.cast_pow, Nat.cast_ofNat]
      rw [show a + (k + 1) = a + k + 1 by omega]
      linarith only [hl, hs])
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  rw [primeBinMass_eq_difference (meshCut_antitone hz.le i (by omega) (by omega))]
  rw [show a + (k + 1) = a + k + 1 by omega]
  ring

theorem mesh_prime_weighted_cost_large (w mass variation : ℕ → ℕ)
    (a n boundary i : ℕ) (ha : 0 < a) (hi : 2048 ≤ i) (hend : a + n + 1 ≤ 32768)
    (hp : ∀ k < n + 1, prefixStep w mass variation (a + k) = true)
    {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z) :
    (∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) *
      primeBinMass (meshCut z i (a + k + 1)) (meshCut z i (a + k))) +
        (a + n + 1 : ℕ)^2 * (boundary : ℝ) ≤
      (a : ℝ)^2 * roundedCost w mass variation a (a + n + 1) boundary := by
  apply mesh_prime_weighted_cost w mass variation a n boundary i ha (by omega) hend hp hz
  intro k hk
  exact meshCut_stored_error hz hlog hi (by omega) (by omega)

/-- The exact outward factor is retained for later density comparisons. -/
theorem mesh_prime_weighted_cost_scaled (w mass variation : ℕ → ℕ)
    (a n boundary i : ℕ) (ha : 0 < a) (hi : 0 < i) (hend : a + n + 1 ≤ 32768)
    (hp : ∀ k < n + 1, prefixStep w mass variation (a + k) = true)
    {z : ℝ} (hz : 1 < z)
    (he : ∀ k ≤ n + 1,
      |2 * primeReciprocalSum (meshCut z i (a + k)) -
        2 * Real.log (Real.log (meshCut z i (a + k))) -
        2 * Pass100Replay.primeReciprocalSeriesConstant| ≤ 1 / 125000) :
    (125001 : ℝ) * ((∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) *
      primeBinMass (meshCut z i (a + k + 1)) (meshCut z i (a + k))) +
        (a + n + 1 : ℕ)^2 * (boundary : ℝ)) ≤
      125000 * ((a : ℝ)^2 * roundedCost w mass variation a (a + n + 1) boundary) := by
  have hh := weighted_cost_transfer_scaled w mass variation a n boundary ha hend hp
    (fun k => -(2 * primeReciprocalSum (meshCut z i (a + k))))
    (fun k => -(2 * Real.log (Real.log (meshCut z i (a + k)))))
    (-(2 * Pass100Replay.primeReciprocalSeriesConstant))
    (by
      intro k hk
      convert he k hk using 1
      rw [show -(2 * primeReciprocalSum (meshCut z i (a + k))) -
          -(2 * Real.log (Real.log (meshCut z i (a + k)))) -
          -(2 * Pass100Replay.primeReciprocalSeriesConstant) =
          -(2 * primeReciprocalSum (meshCut z i (a + k)) -
            2 * Real.log (Real.log (meshCut z i (a + k))) -
            2 * Pass100Replay.primeReciprocalSeriesConstant) by ring, abs_neg])
    (by
      intro k hk
      have hl := meshCut_log_step hz hi (show 0 < a + k by omega)
      have hs := real_log_step (show 0 < a + k by omega) (show a + k < 32768 by omega)
      dsimp only
      simp only [H, Nat.cast_pow, Nat.cast_ofNat]
      rw [show a + (k + 1) = a + k + 1 by omega]
      linarith only [hl, hs])
  convert hh using 1
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  rw [primeBinMass_eq_difference (meshCut_antitone hz.le i (by omega) (by omega))]
  rw [show a + (k + 1) = a + k + 1 by omega]
  ring

theorem mesh_prime_weighted_cost_scaled_large (w mass variation : ℕ → ℕ)
    (a n boundary i : ℕ) (ha : 0 < a) (hi : 2048 ≤ i) (hend : a + n + 1 ≤ 32768)
    (hp : ∀ k < n + 1, prefixStep w mass variation (a + k) = true)
    {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z) :
    (125001 : ℝ) * ((∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) *
      primeBinMass (meshCut z i (a + k + 1)) (meshCut z i (a + k))) +
        (a + n + 1 : ℕ)^2 * (boundary : ℝ)) ≤
      125000 * ((a : ℝ)^2 * roundedCost w mass variation a (a + n + 1) boundary) := by
  apply mesh_prime_weighted_cost_scaled w mass variation a n boundary i ha (by omega) hend hp hz
  intro k hk
  exact meshCut_stored_error hz hlog hi (by omega) (by omega)

def lowerPrimeLoss (z : ℝ) (i j : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (j - i), (lowerWeight (i + k) : ℝ) *
    primeBinMass (meshCut z i (i + k + 1)) (meshCut z i (i + k))) +
      (j : ℝ)^2 * (D - lower j : ℕ)

/-- Actual prime sums satisfy every accepted lower-row inequality at the
stated larger height.  No candidate-main or remainder comparison is assumed. -/
theorem certified_lower_prime_loss {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256)
    (hf : lowerCut i ≠ 0) {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z) :
    (i : ℝ)^2 * (lower i : ℝ) + lowerPrimeLoss z i (lowerCut i) ≤ (i : ℝ)^2 * D := by
  obtain ⟨hij, hj, hrow⟩ := certified_lower_update hi hit hf
  let n := lowerCut i - i - 1
  have hn : i + n + 1 = lowerCut i := by dsimp [n]; omega
  have hlen : n + 1 = lowerCut i - i := by dsimp [n]; omega
  have hp : ∀ k < n + 1, prefixStep lowerWeight lowerMass lowerVariation (i + k) = true := by
    intro k hk
    have hlt : i + k < 32768 := by omega
    exact (prefixes_of_row hlt (all_rows (i + k) hlt.le)).2
  have hc := mesh_prime_weighted_cost_large lowerWeight lowerMass lowerVariation i n
    (D - lower (lowerCut i)) i (by omega) hi (by omega) hp hz hlog
  rw [hn, hlen] at hc
  change lowerPrimeLoss z i (lowerCut i) ≤ _ at hc
  have hr : (lower i : ℝ) + (roundedCost lowerWeight lowerMass lowerVariation i
      (lowerCut i) (D - lower (lowerCut i)) : ℝ) ≤ D := by exact_mod_cast hrow
  have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg (i : ℝ))
  nlinarith only [hc, hm]

theorem certified_lower_prime_loss_scaled {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256)
    (hf : lowerCut i ≠ 0) {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z) :
    (125001 : ℝ) * lowerPrimeLoss z i (lowerCut i) ≤
      125000 * ((i : ℝ)^2 * ((D : ℝ) - (lower i : ℝ))) := by
  obtain ⟨hij, hj, hrow⟩ := certified_lower_update hi hit hf
  let n := lowerCut i - i - 1
  have hn : i + n + 1 = lowerCut i := by dsimp [n]; omega
  have hlen : n + 1 = lowerCut i - i := by dsimp [n]; omega
  have hp : ∀ k < n + 1, prefixStep lowerWeight lowerMass lowerVariation (i + k) = true := by
    intro k hk
    have hlt : i + k < 32768 := by omega
    exact (prefixes_of_row hlt (all_rows (i + k) hlt.le)).2
  have hc := mesh_prime_weighted_cost_scaled_large lowerWeight lowerMass lowerVariation i n
    (D - lower (lowerCut i)) i (by omega) hi (by omega) hp hz hlog
  rw [hn, hlen] at hc
  change (125001 : ℝ) * lowerPrimeLoss z i (lowerCut i) ≤ _ at hc
  have hr : (lower i : ℝ) + (roundedCost lowerWeight lowerMass lowerVariation i
      (lowerCut i) (D - lower (lowerCut i)) : ℝ) ≤ D := by exact_mod_cast hrow
  have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg (i : ℝ))
  nlinarith only [hc, hm]

end
end TwinJacobsthal.Pass126
