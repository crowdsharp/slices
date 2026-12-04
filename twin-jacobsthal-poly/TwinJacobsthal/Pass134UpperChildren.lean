import TwinJacobsthal.Pass134UpperAnchor
import TwinJacobsthal.Pass134UpperBandData
import TwinJacobsthal.Pass128MeshCounts

namespace TwinJacobsthal.Pass134
open Pass124 Pass126 Pass127 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3500000

theorem high_child_scaled {z level : ℝ} (hz : Real.exp 6000 ≤ z) (hl : z^(29:ℝ) ≤ level)
    {j : ℕ} (hj : 29696 ≤ j) (hjt : j ≤ 32768) :
    scaledMain D z (strictSeed z level).upper.weights ≤ upper j := by
  unfold scaledMain
  rw [strictSeed_upper_exact]
  have hentry : ((D+11:ℕ):ℝ) ≤ (upper j:ℝ) := by exact_mod_cast high_upper_band_entry hj hjt
  exact (mul_le_mul_of_nonneg_left (high_child_main hz hl) (Nat.cast_nonneg D)).trans
    ((by norm_num [D] : (D:ℝ)*(1+4/(10^12)) ≤ ((D+11:ℕ):ℝ)).trans hentry)

theorem upper_grid_supported {z : ℝ} (hz : Real.exp 6000 ≤ z) {j : ℕ}
    (hj : j = 23855 ∨ (29696 ≤ j ∧ j ≤ 32768)) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  rcases hj with rfl | ⟨hj,hju⟩
  · exact upper_anchor_grid hz
  · apply high_child_scaled hz _ hj hju
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (6000:ℝ)])
    have hj' : (29696:ℝ) ≤ j := by exact_mod_cast hj
    linarith

/-- Transfer the checked grid row to the actual divided level in its half-open prime bin. -/
theorem divided_seed_supported {z : ℝ} (hz : 1 < z) (hlog : 96000 ≤ Real.log z) {i k p : ℕ}
    (hi : 2048 ≤ i) (hku : k+1 ≤ 32768) (hk : k = 24879 ∨ 30720 ≤ k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (strictSeed p (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) := by
  have hk1 : 1024 ≤ k := by omega
  have hlogp := child_height_from_parent (L:=6000) hz (by linarith) hi (by omega) hku hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hp).1.pos
  have hpa : Real.exp 6000 ≤ (p:ℝ) := (Real.le_log_iff_exp_le hp0).mp hlogp
  have hj : k-1024 = 23855 ∨ (29696 ≤ k-1024 ∧ k-1024 ≤ 32768) := by omega
  exact strictSeed_child_upper_from_grid hz (by omega) hk1 hp (upper_grid_supported hpa hj)

theorem divided_selected_supported (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hz : 1 < z) (hlog : 96000 ≤ Real.log z) {i k p : ℕ}
    (hs : ps.toFinset = strictSievePrimes (p:ℝ))
    (hi : 2048 ≤ i) (hku : k+1 ≤ 32768) (hk : k = 24879 ∨ 30720 ≤ k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (iterate cap n ps hn h5 (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) :=
  (selected_main_le_seed cap n ps hn h5 hs _).trans (divided_seed_supported hz hlog hi hku hk hp)

theorem upper_5490_anchor {z : ℝ} (hz : 1 < z) (hlog : 96016 ≤ Real.log z) :
    scaledMain D (meshCut z 5490 (upperCut 5490))
      (strictSeed (meshCut z 5490 (upperCut 5490)) (z^((5490:ℝ)/1024))).upper.weights ≤
        upper (upperCut 5490) := by
  rw [Pass132.high_upper_anchor_example.1]
  have h := meshCut_large_of_height hz (by norm_num : (0:ℝ)≤6000)
    (by linarith : 16*(6000+1) ≤ Real.log z) (i:=5490) (j:=23855) (by decide) (by decide) (by decide)
  have ha : Real.exp 6000 ≤ meshCut z 5490 23855 := by linarith
  have hb := upper_anchor_grid ha
  have he : (meshCut z 5490 23855)^((23855:ℝ)/1024)=z^((5490:ℝ)/1024) := by
    simpa only [Nat.cast_ofNat] using
      Pass132.mesh_anchor_level (by linarith : 0 ≤ z) 5490 (j:=23855) (by decide)
  rwa [he] at hb

/-- The actual arithmetic upper anchor for row 5490 is now supplied. -/
theorem certified_upper_interval_5490 {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    (child : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < upperCut 5490-5490,
      ∀ p ∈ primeBin (meshCut z 5490 (5490+k+1)) (meshCut z 5490 (5490+k)),
        (lower (5490+k-1024):ℝ) ≤ scaledMain D p (child p))
    (hchildsign : ∀ p ∈ primeBin (meshCut z 5490 (upperCut 5490)) z,
      SieveLower (strictSievePrimes (p:ℝ)) (child p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card = 2) (L : ℕ) :
    (strictIntervalCount z B L:ℝ) ≤
      (L:ℝ)*(sieveV z*((upper 5490:ℝ)/D)) +
        chainRemainder (meshCut z 5490 (upperCut 5490)) z
          (strictSeed (meshCut z 5490 (upperCut 5490)) (z^((5490:ℝ)/1024))).upper.weights child := by
  have ha := upper_5490_anchor hz (by linarith)
  have hs := (strictSeed (meshCut z 5490 (upperCut 5490)) (z^((5490:ℝ)/1024))).upper.certificate.upper
  have hcut : upperCut 5490 ≠ 0 := by rw [Pass132.high_upper_anchor_example.1]; decide
  exact certified_upper_interval hz hlog (by decide) (by decide) hcut _ child ha hchild hs hchildsign B hc hcard L

end
end TwinJacobsthal.Pass134
