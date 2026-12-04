import TwinJacobsthal.Pass157Divided
import TwinJacobsthal.Pass156InitialCount

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass138 Pass139 Pass146 Pass149 Pass150 Pass151 Pass152 Pass153 Pass102.DPMesh
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5500000

def refinedCoveredGrid (j : ℕ) : Prop := quarterGrid j ∨ Pass156.refinedCoveredGrid j

def refinedCoveredChild (z : ℝ) (i p : ℕ) : Prop := refinedCoveredGrid (meshIndex z i p-1024)

def refinedCoveredWeight (p j : ℕ) : Finset ℕ → ℚ :=
  if quarterGrid j then fractionalUpper p j else Pass156.refinedCoveredWeight p j

def refinedRemaining (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) : Finset ℕ → ℚ :=
  if refinedCoveredChild z i p then refinedCoveredWeight p (meshIndex z i p-1024) else remaining p

def refinedResidualBin (k : ℕ) : Prop := 6514 ≤ k ∧ k ≤ 11642

theorem refined_residual_bin_iff (k : ℕ) :
    refinedResidualBin k ↔ Pass147.gapIndex k ∧ ¬ refinedCoveredGrid (k-1024) := by
  unfold refinedResidualBin Pass147.gapIndex refinedCoveredGrid quarterGrid Pass156.refinedCoveredGrid Pass156.refinedGrid highCoveredGrid highAnchorGrid Pass152.fullCoveredGrid
    fractionalGrid Pass151.coveredGrid weightedGrid addedGrid
  omega

private theorem refined_covered_bounds {k : ℕ} (hk : refinedCoveredGrid (k-1024)) :
    11643 ≤ k ∧ k < 12288 := by
  unfold refinedCoveredGrid quarterGrid Pass156.refinedCoveredGrid Pass156.refinedGrid highCoveredGrid highAnchorGrid Pass152.fullCoveredGrid fractionalGrid
    Pass151.coveredGrid weightedGrid addedGrid at hk
  omega

private theorem refined_covered_in_gap {z : ℝ} {i p : ℕ} (hp : refinedCoveredChild z i p) :
    Pass147.initialGap z i p := by
  have h := refined_covered_bounds hp
  exact ⟨by omega,h.2⟩

private theorem refined_combined_divided {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 4374 ≤ i) (hk : refinedCoveredGrid (k-1024))
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (refinedCoveredWeight p (k-1024)) ≤ upper (k-1024) ∧
      SieveUpper (strictSievePrimes (p:ℝ)) (refinedCoveredWeight p (k-1024)) ∧
      fullNorm p (refinedCoveredWeight p (k-1024)) ≤ dividedLevel z i p*sieveV p/10^69 := by
  by_cases hr : quarterGrid (k-1024)
  · rw [refinedCoveredWeight,if_pos hr]
    exact quarter_divided hz (by linarith) hi hr hp
  rw [refinedCoveredWeight,if_neg hr]
  have hg := hk.resolve_left hr
  by_cases hq : Pass156.refinedGrid (k-1024)
  · rw [Pass156.refinedCoveredWeight,if_pos hq]
    exact previous_divided_tight hz (by linarith) hi hq hp
  rw [Pass156.refinedCoveredWeight,if_neg hq]
  have hg := hg.resolve_left hq
  have hprior : scaledMain D p (highCoveredWeight p (k-1024)) ≤ upper (k-1024) ∧
      SieveUpper (strictSievePrimes (p:ℝ)) (highCoveredWeight p (k-1024)) ∧
      fullNorm p (highCoveredWeight p (k-1024)) ≤ dividedLevel z i p*sieveV p/10^69 := by
    by_cases ha : highAnchorGrid (k-1024)
    · rw [highCoveredWeight,if_pos ha]
      exact high_anchor_divided hz (by linarith) hi ha hp
    rw [highCoveredWeight,if_neg ha]
    have hcovered := hg.resolve_left ha
    by_cases hf : fractionalGrid (k-1024)
    · rw [Pass152.fractionCoveredWeight,if_pos hf]
      exact fractional_divided hz (by linarith) hi hf hp
    rw [Pass152.fractionCoveredWeight,if_neg hf]
    have hc := hcovered.resolve_left hf
    by_cases h : weightedGrid (k-1024)
    · rw [Pass151.coveredWeight,if_pos h]
      have hm := weighted_divided_twelve_lower_height hz (by linarith) (by omega) h hp
      exact ⟨hm.1,hm.2.1,twelfth_weighted_divided_norm hz (by linarith) (by omega) h hp⟩
    · rw [Pass151.coveredWeight,if_neg h]
      have h' := hc.resolve_left h
      have hm := weighted_divided_thirteen hz (by linarith) hi h' hp
      exact ⟨hm.1,hm.2.1,thirteenth_weighted_divided_norm hz (by linarith) hi h' hp⟩
  exact hprior

private theorem refined_covered_slab_mass {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i lo hi : ℕ} (hi₀ : 4374 ≤ i) (hlo : 0 < lo) (hh : lo ≤ hi) (hhi : hi ≤ 12288) :
    primeBinMass (meshCut z i hi) (meshCut z i lo) ≤
      2*((hi:ℝ)/lo-1)+2/125000 := by
  let a := meshCut z i hi
  let b := meshCut z i lo
  have hab : a ≤ b := meshCut_antitone hz.le i hlo hh
  have hi₂ : 2048 ≤ i := by omega
  have ha := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₂ (j:=hi) (by omega) (by omega)))
  have hb := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₂ (j:=lo) hlo (by omega)))
  have hL : (0:ℝ) < (lo:ℕ) := by exact_mod_cast hlo
  have hH : (0:ℝ) < (hi:ℕ) := by exact_mod_cast (hlo.trans_le hh)
  have hl : Real.log (Real.log b)-Real.log (Real.log a) ≤ (hi:ℝ)/lo-1 := by
    have he := Real.log_le_sub_one_of_pos (div_pos hH hL)
    rw [Real.log_div hH.ne' hL.ne'] at he
    unfold b a
    rw [meshCut_loglog hz (by omega : 0 < i) hlo,
      meshCut_loglog hz (by omega : 0 < i) (hlo.trans_le hh)]
    linarith only [he]
  rw [primeBinMass_eq_difference hab]
  change 2*(primeReciprocalSum b-primeReciprocalSum a) ≤ _
  linarith only [ha.1,hb.2,hl]

theorem refined_remainder_sum {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 4374 ≤ i) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (remaining : ℕ → Finset ℕ → ℚ) :
    (∑ p ∈ P.filter (refinedCoveredChild z i), 2*fullNorm p (refinedRemaining z i remaining p)) ≤
      z^((i:ℝ)/1024)*sieveV z/10^69 := by
  let S := P.filter (refinedCoveredChild z i)
  let L := z^((i:ℝ)/1024)
  have hsub : S ⊆ primeBin (meshCut z i 12288) (meshCut z i 11643) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have h := refined_covered_bounds hp'.2
    have hb := mesh_index_bin hz (hP p hp'.1) (show 0 < meshIndex z i p by omega)
    obtain ⟨hprime,hlo,hhi⟩ := mem_primeBin.mp hb
    exact mem_primeBin.mpr ⟨hprime,
      (meshCut_antitone hz.le i (show 0 < meshIndex z i p+1 by omega)
        (show meshIndex z i p+1 ≤ 12288 by omega)).trans hlo,
      hhi.trans_le (meshCut_antitone hz.le i (by decide : 0 < 11643) h.1)⟩
  have hm : (∑ p ∈ S,2/(p:ℝ)) ≤ 1/9 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((refined_covered_slab_mass hz hlog hi (lo:=11643) (hi:=12288) (by decide) (by decide)
        (by decide)).trans (by norm_num))
  have hnon : 0 ≤ L*sieveV z := mul_nonneg (Real.rpow_nonneg (by linarith) _) (sieveV_pos z).le
  have hpBound : ∀ p ∈ S,
      2*fullNorm p (refinedRemaining z i remaining p) ≤ (8*L*sieveV z/10^69)*(2/(p:ℝ)) := by
    intro p hp
    have hcov := (Finset.mem_filter.mp hp).2
    have hbin := refined_covered_bounds hcov
    have hmem := mem_primeBin.mp (hsub hp)
    have hx : meshCut z i 12288 ≤ (p:ℝ) := hmem.2.1
    have hcoef := density_mesh_coefficient hz hlog (show 2048 ≤ i by omega)
      (by decide : 0 < 12288) (by decide : 12288 ≤ 32768) hx
    have hir : (4374:ℝ) ≤ i := by exact_mod_cast hi
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4374) hir 2
    have hl : sieveV p/sieveV z ≤ 8 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)^2)
      norm_num only [Nat.cast_ofNat] at hcoef
      linarith only [hcoef,hs]
    have hV := (div_le_iff₀ (sieveV_pos z)).mp hl
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hmem.1.pos
    have hn : 0 ≤ dividedLevel z i p := div_nonneg (Real.rpow_nonneg (by linarith) _) hp₀.le
    have hb := mesh_index_bin hz hmem.1 (show 0 < meshIndex z i p by omega)
    have hnorm := (refined_combined_divided hz hlog hi hcov hb).2.2
    rw [refinedRemaining,if_pos hcov]
    calc
      _ ≤ 2*(dividedLevel z i p*sieveV p/10^69) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
      _ ≤ 2*(dividedLevel z i p*(8*sieveV z)/10^69) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV hn) (by norm_num)) (by norm_num)
      _ = _ := by unfold dividedLevel L; ring
  calc
    _ ≤ ∑ p ∈ S,(8*L*sieveV z/10^69)*(2/(p:ℝ)) := Finset.sum_le_sum hpBound
    _ = (8*L*sieveV z/10^69)*(∑ p ∈ S,2/(p:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (8*L*sieveV z/10^69)*(1/9) := mul_le_mul_of_nonneg_left hm (by
      rw [mul_assoc]
      exact div_nonneg (mul_nonneg (by norm_num) hnon) (by norm_num))
    _ ≤ _ := by change _ ≤ L*sieveV z/10^69; linarith only [hnon]

theorem certified_refined_initial_count {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 4374 ≤ i) (hit : i < 32256) (htop : lowerCut i = 32256)
    (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, refinedResidualBin (i+k) →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      refinedResidualBin (meshIndex z i p) → SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      ((101/10^15+1/10^69)*z^((i:ℝ)/1024)*sieveV z +
        ∑ p ∈ (primeBin (meshCut z i (lowerCut i)) z).filter
          (fun p => refinedResidualBin (meshIndex z i p)), 2*fullNorm p (remaining p)) ≤
      strictIntervalCount z B L := by
  let P := primeBin (meshCut z i (lowerCut i)) z
  let w := refinedRemaining z i remaining
  have hmain : ∀ k < lowerCut i-i, Pass147.gapIndex (i+k) →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (w p) ≤ upper (i+k-1024) := by
    intro k hk hg p hp
    have hidx := fine_index_eq hz (show 0 < i by omega) (show 0 < i+k by omega) hp
    by_cases hw : refinedCoveredChild z i p
    · have hw' : refinedCoveredGrid (i+k-1024) := by simpa only [refinedCoveredChild,hidx] using hw
      simpa only [w,refinedRemaining,if_pos hw,hidx] using (refined_combined_divided hz hlog hi hw' hp).1
    · have hw' : ¬ refinedCoveredGrid (i+k-1024) := by simpa only [refinedCoveredChild,hidx] using hw
      simpa only [w,refinedRemaining,if_neg hw] using hchild k hk ((refined_residual_bin_iff _).mpr ⟨hg,hw'⟩) p hp
  have hsign : ∀ p ∈ P, Pass147.initialGap z i p → SieveUpper (strictSievePrimes (p:ℝ)) (w p) := by
    intro p hp hg
    by_cases hw : refinedCoveredChild z i p
    · have h := refined_covered_bounds hw
      have hb := mesh_index_bin hz (mem_primeBin.mp hp).1 (show 0 < meshIndex z i p by omega)
      simpa only [w,refinedRemaining,if_pos hw] using (refined_combined_divided hz hlog hi hw hb).2.1
    · simpa only [w,refinedRemaining,if_neg hw] using hchildsign p hp ((refined_residual_bin_iff _).mpr ⟨hg,hw⟩)
  have h := Pass147.certified_initial_count hz hlog (by omega) hit htop w hmain hsign B hc hcard L
  have hsplit :
      (∑ p ∈ P.filter (Pass147.initialGap z i),2*fullNorm p (w p)) =
        (∑ p ∈ P.filter (refinedCoveredChild z i),2*fullNorm p (w p)) +
        (∑ p ∈ P.filter (fun p => refinedResidualBin (meshIndex z i p)),2*fullNorm p (remaining p)) := by
    rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hw : refinedCoveredChild z i p
    · have hg := refined_covered_in_gap hw
      have hn : ¬ refinedResidualBin (meshIndex z i p) := fun h => ((refined_residual_bin_iff _).mp h).2 hw
      simp only [if_pos hw,if_pos hg,if_neg hn,add_zero]
    · by_cases hg : Pass147.initialGap z i p
      · have hr : refinedResidualBin (meshIndex z i p) := (refined_residual_bin_iff _).mpr ⟨hg,hw⟩
        simp only [if_neg hw,if_pos hg,if_pos hr,zero_add,w,refinedRemaining]
      · have hr : ¬ refinedResidualBin (meshIndex z i p) := fun h => hg ((refined_residual_bin_iff _).mp h).1
        simp only [if_neg hw,if_neg hg,if_neg hr,add_zero]
  change (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
    ((101/10^15)*z^((i:ℝ)/1024)*sieveV z +
      ∑ p ∈ P.filter (Pass147.initialGap z i),2*fullNorm p (w p)) ≤ strictIntervalCount z B L at h
  rw [hsplit] at h
  have hr := refined_remainder_sum hz hlog hi P (fun p hp => (mem_primeBin.mp hp).1) remaining
  refine le_trans ?_ h
  dsimp [w] at h hr ⊢
  linarith only [hr]

end
end TwinJacobsthal.Pass157
