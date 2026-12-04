import TwinJacobsthal.Pass134MiddleBand
import TwinJacobsthal.Pass133LowerRows

namespace TwinJacobsthal.Pass134
open Pass126 Pass128 Pass129 Pass133 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

/-- The bins with indices at least 24879 occupy the smaller-prime part of the chain. -/
def upperChildWithSeed (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) : Finset ℕ → ℚ :=
  if (p:ℝ) < meshCut z i 24879 then
    (strictSeed (p:ℝ) (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights
  else remaining p

theorem upper_child_with_seed_grid {z : ℝ} (hz : 1 < z) (hlog : 96000 ≤ Real.log z)
    {i k p : ℕ} (hi : 2048 ≤ i) (hku : k+1 ≤ 32768) (hk0 : 0 < k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k))
    (remaining : ℕ → Finset ℕ → ℚ)
    (hr : k < 24879 → scaledMain D p (remaining p) ≤ upper (k-1024)) :
    scaledMain D p (upperChildWithSeed z i remaining p) ≤ upper (k-1024) := by
  by_cases hk : 24879 ≤ k
  · have hmem := (mem_primeBin.mp hp).2.2
    have hcut := meshCut_antitone hz.le i (by decide : 0 < 24879) hk
    simpa only [upperChildWithSeed,if_pos (hmem.trans_le hcut)] using divided_seed_from_24879 hz hlog hi hku hk hp
  · have hmem := (mem_primeBin.mp hp).2.1
    have hcut := meshCut_antitone hz.le i (show 0 < k+1 by omega) (show k+1 ≤ 24879 by omega)
    simpa only [upperChildWithSeed,if_neg (not_lt_of_ge (hcut.trans hmem))] using hr (by omega)

theorem upper_child_with_seed_sign {z : ℝ} {i p : ℕ} (remaining : ℕ → Finset ℕ → ℚ)
    (hr : meshCut z i 24879 ≤ (p:ℝ) → SieveUpper (strictSievePrimes (p:ℝ)) (remaining p)) :
    SieveUpper (strictSievePrimes (p:ℝ)) (upperChildWithSeed z i remaining p) := by
  unfold upperChildWithSeed
  split_ifs with h
  · exact (strictSeed (p:ℝ) (z^((i:ℝ)/1024)/(p:ℝ))).upper.certificate.upper
  · exact hr (le_of_not_gt h)

/-- The terminal lower anchor and the full high band of upper children are supplied. -/
theorem certified_lower_interval_resolved_children {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 2048 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, i+k < 24879 →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i 24879 ≤ (p:ℝ) → SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        ∑ p ∈ primeBin (meshCut z i (lowerCut i)) z,
          2*(sieveRemainder (strictSievePrimes (p:ℝ)) (upperChildWithSeed z i remaining p) (fun _ => 2):ℝ)) ≤
        strictIntervalCount z B L := by
  apply certified_lower_interval_terminal hz hlog hi hit htop (upperChildWithSeed z i remaining) _ _ B hc hcard L
  · intro k hk p hp
    exact upper_child_with_seed_grid hz (by linarith) hi (by omega) (by omega) hp remaining
      (fun h => hchild k hk h p hp)
  · intro p hp
    exact upper_child_with_seed_sign remaining (hchildsign p hp)

end
end TwinJacobsthal.Pass134
