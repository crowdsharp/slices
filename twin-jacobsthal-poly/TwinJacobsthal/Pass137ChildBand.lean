import TwinJacobsthal.Pass136ChildBand
import TwinJacobsthal.Pass137TriangleGrid
import TwinJacobsthal.Pass137HighMiddle

namespace TwinJacobsthal.Pass137
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass134 Pass135 Pass136 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3500000

theorem divided_seed_triangle {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z) {i k p : ℕ}
    (hi : 2048 ≤ i) (hk : 6247 ≤ k) (hkt : k ≤ 6513)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (strictSeed p (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) := by
  have h := mesh_density_cutoff_large hz hlog hi (j:=k+1) (by omega) (by omega)
  have hpa := h.trans (mem_primeBin.mp hp).2.1
  exact strictSeed_child_upper_from_grid hz (by omega) (by omega) hp
    (triangle_upper_seed_grid hpa (by omega) (by omega))

theorem divided_seed_high_middle {z : ℝ} (hz : 1 < z) (hlog : 96000 ≤ Real.log z) {i k p : ℕ}
    (hi : 2048 ≤ i) (hk : 23974 ≤ k) (hkt : k ≤ 24878)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (strictSeed p (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) := by
  have hlogp := child_height_from_parent (L:=6000) hz (by linarith) hi (by omega) (show k+1 ≤ 32768 by omega) hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hp).1.pos
  have hpa : Real.exp 6000 ≤ (p:ℝ) := (Real.le_log_iff_exp_le hp0).mp hlogp
  exact strictSeed_child_upper_from_grid hz (by omega) (by omega) hp
    (high_middle_seed_scaled hpa (by omega) (by omega))

def upperChildMiddleBand (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) : Finset ℕ → ℚ :=
  if meshCut z i 6514 ≤ (p:ℝ) ∨ (p:ℝ) < meshCut z i 23974 then
    (strictSeed (p:ℝ) (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights
  else remaining p

theorem upper_child_middle_band_grid {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 2048 ≤ i) (hk : 3073 ≤ k) (hku : k+1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k))
    (remaining : ℕ → Finset ℕ → ℚ)
    (hr : 6514 ≤ k → k < 23974 → scaledMain D p (remaining p) ≤ upper (k-1024)) :
    scaledMain D p (upperChildMiddleBand z i remaining p) ≤ upper (k-1024) := by
  by_cases hlow : k ≤ 6513
  · have hcut := meshCut_antitone hz.le i (show 0 < k+1 by omega) (show k+1 ≤ 6514 by omega)
    have hp' := hcut.trans (mem_primeBin.mp hp).2.1
    simp only [upperChildMiddleBand,if_pos (Or.inl hp')]
    by_cases ht : k ≤ 6246
    · by_cases he : k ≤ 5120
      · exact divided_seed_early hz (by linarith) hi hk he hp
      · exact divided_seed_through_pair_band hz hlog hi (by omega) ht hp
    · exact divided_seed_triangle hz hlog hi (by omega) hlow hp
  by_cases hhigh : 23974 ≤ k
  · have hcut := meshCut_antitone hz.le i (by decide : 0 < 23974) hhigh
    have hp' := (mem_primeBin.mp hp).2.2.trans_le hcut
    simp only [upperChildMiddleBand,if_pos (Or.inr hp')]
    by_cases ht : k ≤ 24878
    · exact divided_seed_high_middle hz (by linarith) hi hhigh ht hp
    · exact divided_seed_from_24879 hz (by linarith) hi hku (by omega) hp
  · have hc₁ := meshCut_antitone hz.le i (by decide : 0 < 6514) (show 6514 ≤ k by omega)
    have hc₂ := meshCut_antitone hz.le i (show 0 < k+1 by omega) (show k+1 ≤ 23974 by omega)
    have hn₁ := not_le_of_gt ((mem_primeBin.mp hp).2.2.trans_le hc₁)
    have hn₂ := not_lt_of_ge (hc₂.trans (mem_primeBin.mp hp).2.1)
    simp only [upperChildMiddleBand, not_or_intro hn₁ hn₂, if_false]
    exact hr (by omega) (by omega)

theorem upper_child_middle_band_sign {z : ℝ} {i p : ℕ} (remaining : ℕ → Finset ℕ → ℚ)
    (hr : meshCut z i 23974 ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
      SieveUpper (strictSievePrimes (p:ℝ)) (remaining p)) :
    SieveUpper (strictSievePrimes (p:ℝ)) (upperChildMiddleBand z i remaining p) := by
  unfold upperChildMiddleBand
  split_ifs with h
  · exact (strictSeed (p:ℝ) (z^((i:ℝ)/1024)/(p:ℝ))).upper.certificate.upper
  · have hh := not_or.mp h
    exact hr (le_of_not_gt hh.2) (lt_of_not_ge hh.1)

theorem certified_lower_interval_middle_band {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 3073 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, 6514 ≤ i+k → i+k < 23974 →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i 23974 ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
        SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        ∑ p ∈ primeBin (meshCut z i (lowerCut i)) z,
          2*(sieveRemainder (strictSievePrimes (p:ℝ)) (upperChildMiddleBand z i remaining p) (fun _ => 2):ℝ)) ≤
        strictIntervalCount z B L := by
  apply certified_lower_interval_terminal hz hlog (by omega) hit htop (upperChildMiddleBand z i remaining) _ _ B hc hcard L
  · intro k hk p hp
    exact upper_child_middle_band_grid hz hlog (by omega) (by omega) (by omega) hp remaining
      (fun h₁ h₂ => hchild k hk h₁ h₂ p hp)
  · intro p hp
    exact upper_child_middle_band_sign remaining (hchildsign p hp)

end
end TwinJacobsthal.Pass137
