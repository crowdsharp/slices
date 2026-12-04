import TwinJacobsthal.Pass127DensityCost
import TwinJacobsthal.Pass126MeshAnchors

namespace TwinJacobsthal.Pass127
open scoped BigOperators
open Pass126 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

/-- The previously stored upper-row check, exposed with its full inequality. -/
theorem certified_upper_update {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256)
    (hf : upperCut i ≠ 0) :
    i < upperCut i ∧ upperCut i ≤ 32256 ∧
      D + roundedCost upperWeight upperMass upperVariation i (upperCut i)
        (upper (upperCut i) - D) ≤ upper i := by
  have h := all_rows i (by omega)
  obtain ⟨pu, pl⟩ := prefixes_of_row (show i < 32768 by omega) h
  let check := decide (i < upperCut i) && decide (upperCut i ≤ 32256) &&
    decide (D + roundedCost upperWeight upperMass upperVariation i (upperCut i)
      (upper (upperCut i) - D) ≤ upper i)
  cases hc : check with
  | true => simpa [check, and_assoc] using hc
  | false =>
    dsimp only [check] at hc
    simp [rowOK, Id.run, show i < 32768 by omega, pu, pl,
      show ¬i < 2048 by omega, show ¬32256 ≤ i by omega, hf, hc] at h

def lowerDensityLoss (z : ℝ) (i j : ℕ) : ℝ :=
  densityLoss z i j (fun k => upper (k - 1024) - D) (D - lower j)

def upperDensityLoss (z : ℝ) (i j : ℕ) : ℝ :=
  densityLoss z i j (fun k => D - lower (k - 1024)) (upper j - D)

/-- The stored lower row now bounds its actual density-weighted prime loss. -/
theorem certified_lower_density_loss {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256) (hf : lowerCut i ≠ 0) :
    (lower i : ℝ) + lowerDensityLoss z i (lowerCut i) ≤ D := by
  obtain ⟨hij, hj, hrow⟩ := certified_lower_update hi hit hf
  have hc := density_cost_transfer hz hlog i (lowerCut i) hi hij (by omega)
    lowerWeight lowerMass lowerVariation (fun k => upper (k - 1024) - D) (D - lower (lowerCut i))
    (by
      intro k hk
      exact (prefixes_of_row (by omega) (all_rows (i + k) (by omega))).2)
    (by
      intro k hk
      simp only [lowerWeight, if_neg (show ¬i + k < 2048 by omega)])
  have hr : (lower i : ℝ) + roundedCost lowerWeight lowerMass lowerVariation i
      (lowerCut i) (D - lower (lowerCut i)) ≤ D := by exact_mod_cast hrow
  change lowerDensityLoss z i (lowerCut i) ≤ _ at hc
  linarith only [hc, hr]

/-- The opposite-sign stored upper row has the matching density-weighted bound. -/
theorem certified_upper_density_loss {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256) (hf : upperCut i ≠ 0) :
    (D : ℝ) + upperDensityLoss z i (upperCut i) ≤ upper i := by
  obtain ⟨hij, hj, hrow⟩ := certified_upper_update hi hit hf
  have hc := density_cost_transfer hz hlog i (upperCut i) hi hij (by omega)
    upperWeight upperMass upperVariation (fun k => D - lower (k - 1024)) (upper (upperCut i) - D)
    (by
      intro k hk
      exact (prefixes_of_row (by omega) (all_rows (i + k) (by omega))).1)
    (by intro k hk; rfl)
  have hr : (D : ℝ) + roundedCost upperWeight upperMass upperVariation i
      (upperCut i) (upper (upperCut i) - D) ≤ upper i := by exact_mod_cast hrow
  change upperDensityLoss z i (upperCut i) ≤ _ at hc
  linarith only [hc, hr]

theorem manuscript_anchor_density_losses {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z) :
    (114425116 : ℝ) + lowerDensityLoss z 4374 (lowerCut 4374) ≤ 10^12 ∧
    (11557982012 : ℝ) + lowerDensityLoss z 4384 (lowerCut 4384) ≤ 10^12 ∧
    (49466906782 : ℝ) + lowerDensityLoss z 4418 (lowerCut 4418) ≤ 10^12 := by
  have h1 := certified_lower_density_loss hz hlog (i := 4374) (by decide) (by decide)
    (lowerCut_nonzero_of_lower_pos (by decide) (by decide) (by rw [manuscript_anchors.1]; decide))
  have h2 := certified_lower_density_loss hz hlog (i := 4384) (by decide) (by decide)
    (lowerCut_nonzero_of_lower_pos (by decide) (by decide) (by rw [manuscript_anchors.2.1]; decide))
  have h3 := certified_lower_density_loss hz hlog (i := 4418) (by decide) (by decide)
    (lowerCut_nonzero_of_lower_pos (by decide) (by decide) (by rw [manuscript_anchors.2.2]; decide))
  rw [manuscript_anchors.1] at h1
  rw [manuscript_anchors.2.1] at h2
  rw [manuscript_anchors.2.2] at h3
  exact ⟨by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h1,
    by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h2,
    by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h3⟩

end
end TwinJacobsthal.Pass127
