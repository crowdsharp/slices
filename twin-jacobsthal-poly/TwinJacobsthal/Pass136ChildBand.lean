import TwinJacobsthal.Pass136PairedGrid
import TwinJacobsthal.Pass135ChildBands
import TwinJacobsthal.Pass134LowerRowChildren

namespace TwinJacobsthal.Pass136
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass134 Pass135 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3500000

theorem divided_seed_through_pair_band {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z) {i k p : ℕ}
    (hi : 2048 ≤ i) (hk : 5121 ≤ k) (hkt : k ≤ 6246)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (strictSeed p (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) := by
  have h := mesh_density_cutoff_large hz hlog hi (j:=k+1) (by omega) (by omega)
  have hpa := h.trans (mem_primeBin.mp hp).2.1
  apply strictSeed_child_upper_from_grid hz (by omega) (by omega) hp
  by_cases hmid : k ≤ 6020
  · exact cubic_upper_seed_grid hpa (by omega) (by omega)
  · exact paired_upper_seed_grid hpa (by omega) (by omega)

def upperChildCubicBand (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) : Finset ℕ → ℚ :=
  if meshCut z i 6247 ≤ (p:ℝ) then
    (strictSeed (p:ℝ) (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights
  else upperChildWithSeed z i remaining p

theorem upper_child_cubic_band_grid {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 2048 ≤ i) (hk : 3073 ≤ k) (hku : k+1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k))
    (remaining : ℕ → Finset ℕ → ℚ)
    (hr : 6247 ≤ k → k < 24879 → scaledMain D p (remaining p) ≤ upper (k-1024)) :
    scaledMain D p (upperChildCubicBand z i remaining p) ≤ upper (k-1024) := by
  by_cases h : k ≤ 6246
  · have hcut := meshCut_antitone hz.le i (show 0 < k+1 by omega) (show k+1 ≤ 6247 by omega)
    have hp' := hcut.trans (mem_primeBin.mp hp).2.1
    simp only [upperChildCubicBand,if_pos hp']
    by_cases he : k ≤ 5120
    · exact divided_seed_early hz (by linarith) hi hk he hp
    · exact divided_seed_through_pair_band hz hlog hi (by omega) h hp
  · have hcut := meshCut_antitone hz.le i (by decide : 0 < 6247) (show 6247 ≤ k by omega)
    have hp' := (mem_primeBin.mp hp).2.2.trans_le hcut
    simpa only [upperChildCubicBand,if_neg (not_le_of_gt hp')] using
      upper_child_with_seed_grid hz (by linarith) hi hku (by omega) hp remaining (hr (by omega))

theorem upper_child_cubic_band_sign {z : ℝ} {i p : ℕ} (remaining : ℕ → Finset ℕ → ℚ)
    (hr : meshCut z i 24879 ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6247 →
      SieveUpper (strictSievePrimes (p:ℝ)) (remaining p)) :
    SieveUpper (strictSievePrimes (p:ℝ)) (upperChildCubicBand z i remaining p) := by
  unfold upperChildCubicBand
  split_ifs with h
  · exact (strictSeed (p:ℝ) (z^((i:ℝ)/1024)/(p:ℝ))).upper.certificate.upper
  · exact upper_child_with_seed_sign remaining (fun h' => hr h' (lt_of_not_ge h))

theorem certified_lower_interval_cubic_band {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 3073 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, 6247 ≤ i+k → i+k < 24879 →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i 24879 ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6247 →
        SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        ∑ p ∈ primeBin (meshCut z i (lowerCut i)) z,
          2*(sieveRemainder (strictSievePrimes (p:ℝ)) (upperChildCubicBand z i remaining p) (fun _ => 2):ℝ)) ≤
        strictIntervalCount z B L := by
  apply certified_lower_interval_terminal hz hlog (by omega) hit htop (upperChildCubicBand z i remaining) _ _ B hc hcard L
  · intro k hk p hp
    exact upper_child_cubic_band_grid hz (by linarith) (by omega) (by omega) (by omega) hp remaining
      (fun h₁ h₂ => hchild k hk h₁ h₂ p hp)
  · intro p hp
    exact upper_child_cubic_band_sign remaining (hchildsign p hp)


end
end TwinJacobsthal.Pass136
