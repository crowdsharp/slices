import TwinJacobsthal.Pass126PrimeMeshTransfer

namespace TwinJacobsthal.Pass126
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 2000000

theorem lowerCut_nonzero_of_lower_pos {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256)
    (hp : 0 < lower i) : lowerCut i ≠ 0 := by
  intro hf
  have h := all_rows i (by omega)
  obtain ⟨pu, pl⟩ := prefixes_of_row (show i < 32768 by omega) h
  simp [rowOK, Id.run, show i < 32768 by omega, pu, pl,
    show ¬i < 2048 by omega, show ¬32256 ≤ i by omega, hf, Nat.ne_of_gt hp] at h
  split_ifs at h <;> simp_all

theorem positive_row_prime_loss {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256)
    (hp : 0 < lower i) {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z) :
    lowerPrimeLoss z i (lowerCut i) ≤ (i : ℝ)^2 * ((D : ℝ) - (lower i : ℝ)) := by
  have h := certified_lower_prime_loss hi hit (lowerCut_nonzero_of_lower_pos hi hit hp) hz hlog
  nlinarith only [h]

/-- The three printed anchors now have actual reciprocal-prime loss bounds.
These are components of the signed arithmetic comparison, not final counts. -/
theorem manuscript_anchor_prime_losses {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z) :
    lowerPrimeLoss z 4374 (lowerCut 4374) ≤ (4374 : ℝ)^2 * (10^12 - 114425116) ∧
    lowerPrimeLoss z 4384 (lowerCut 4384) ≤ (4384 : ℝ)^2 * (10^12 - 11557982012) ∧
    lowerPrimeLoss z 4418 (lowerCut 4418) ≤ (4418 : ℝ)^2 * (10^12 - 49466906782) := by
  have h1 := positive_row_prime_loss (i := 4374) (by decide) (by decide)
    (by rw [manuscript_anchors.1]; decide) hz hlog
  have h2 := positive_row_prime_loss (i := 4384) (by decide) (by decide)
    (by rw [manuscript_anchors.2.1]; decide) hz hlog
  have h3 := positive_row_prime_loss (i := 4418) (by decide) (by decide)
    (by rw [manuscript_anchors.2.2]; decide) hz hlog
  rw [manuscript_anchors.1] at h1
  rw [manuscript_anchors.2.1] at h2
  rw [manuscript_anchors.2.2] at h3
  exact ⟨by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h1,
    by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h2,
    by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h3⟩

end
end TwinJacobsthal.Pass126
