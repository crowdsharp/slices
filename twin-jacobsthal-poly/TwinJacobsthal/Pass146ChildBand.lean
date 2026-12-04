import TwinJacobsthal.Pass146Divided
import TwinJacobsthal.Pass145MediumChildBand

namespace TwinJacobsthal.Pass146
open Pass126 Pass127 Pass128 Pass133 Pass137 Pass138 Pass139 Pass140 Pass141 Pass142 Pass143 Pass144 Pass145 Pass102.DPMesh
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

def InSweepBand (z : ℝ) (i p : ℕ) : Prop :=
  sweepFirstBin ≤ meshIndex z i p ∧ meshIndex z i p < Pass145.mediumFirstBin

def upperChildSweep (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) :
    Finset ℕ → ℚ :=
  if InSweepBand z i p then
    let j := meshIndex z i p-1024
    Pass146.scheduledUpper Pass146.plan (sweepDepth j) p (j/32)
  else upperChildMedium z i remaining p

def sweepChildRemainder (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) : ℝ :=
  if InSweepBand z i p then
    (3*10^62)*dividedLevel z i p*sieveV p/10^76
  else mediumChildRemainder z i remaining p

theorem mesh_index_in_range {z : ℝ} (hz : 1 < z) {i p lo up : ℕ} (hi : 0 < i)
    (hpos : 0 < lo) (hold : 0 < up) (hp : p.Prime) (hlo : meshCut z i up ≤ (p:ℝ)) (hhi : (p:ℝ) < meshCut z i lo) :
    lo ≤ meshIndex z i p ∧ meshIndex z i p < up := by
  have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlo' := (log_scale_above_mesh hz hi hold hlo).2
  have hhi' := Real.log_lt_log hp₀ hhi
  rw [meshCut,Real.log_rpow (by linarith : 0 < z),div_mul_eq_mul_div] at hhi'
  have hhi₂ := (lt_div_iff₀ (by exact_mod_cast hpos : (0:ℝ)<(lo:ℝ))).mp hhi'
  have h₁ : lo < ⌈(i:ℝ)*Real.log z/Real.log (p:ℝ)⌉₊ :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ hlp).mpr (by nlinarith only [hhi₂]))
  have h₂ : ⌈(i:ℝ)*Real.log z/Real.log (p:ℝ)⌉₊ ≤ up :=
    Nat.ceil_le.mpr ((div_le_iff₀ hlp).mpr hlo')
  unfold meshIndex
  omega

theorem mesh_index_bin {z : ℝ} (hz : 1 < z) {i p : ℕ}
    (hp : p.Prime) (hk : 0 < meshIndex z i p) :
    p ∈ primeBin (meshCut z i (meshIndex z i p+1)) (meshCut z i (meshIndex z i p)) := by
  let k := meshIndex z i p
  let r := (i:ℝ)*Real.log z/Real.log (p:ℝ)
  have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have he : k+1 = ⌈r⌉₊ := by
    have hh : k=⌈r⌉₊-1 := rfl
    omega
  have hle : r ≤ ((k+1:ℕ):ℝ) := by rw [he]; exact Nat.le_ceil _
  have hklt : (k:ℝ) < r := Nat.lt_ceil.mp (by omega)
  have h₁ := (div_le_iff₀ hlp).mp hle
  have h₂ := (lt_div_iff₀ hlp).mp hklt
  have hz₀ : (0:ℝ) < z := by linarith
  have hm : meshCut z i (k+1) ≤ (p:ℝ) := by
    apply (Real.log_le_log_iff (meshCut_pos hz₀ _ _) hp₀).mp
    rw [meshCut,Real.log_rpow hz₀,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (Real.log (p:ℝ))] using h₁)
  have hn : (p:ℝ) < meshCut z i k := by
    apply (Real.log_lt_log_iff hp₀ (meshCut_pos hz₀ _ _)).mp
    rw [meshCut,Real.log_rpow hz₀,div_mul_eq_mul_div]
    exact (lt_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (Real.log (p:ℝ))] using h₂)
  exact mem_primeBin.mpr ⟨hp,hm,hn⟩


theorem sweep_child_grid {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : 3073 ≤ k) (hku : k+1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k))
    (remaining : ℕ → Finset ℕ → ℚ)
    (hr : 6514 ≤ k → k < sweepFirstBin → scaledMain D p (remaining p) ≤ upper (k-1024)) :
    scaledMain D p (upperChildSweep z i remaining p) ≤ upper (k-1024) := by
  have hidx := fine_index_eq hz (show 0 < i by omega) (show 0 < k by omega) hp
  by_cases ht : sweepFirstBin ≤ k ∧ k < Pass145.mediumFirstBin
  · have hs : InSweepBand z i p := by simpa only [InSweepBand,hidx] using ht
    simpa only [upperChildSweep,if_pos hs,hidx] using
      (sweep_divided_main_budget hz (by omega) ht.1 ht.2 (sweep_height_ready hi hlog _) hp).1
  · have hs : ¬ InSweepBand z i p := by simpa only [InSweepBand,hidx] using ht
    simp only [upperChildSweep,if_neg hs]
    exact medium_child_grid hz hlog hi hk hku hp remaining (fun h₁ h₂ => hr h₁ (by omega))

theorem sweep_child_sign {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i p : ℕ} (hi : 3073 ≤ i) (hp : p.Prime) (remaining : ℕ → Finset ℕ → ℚ)
    (hr : meshCut z i (sweepFirstBin) ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
      SieveUpper (strictSievePrimes (p:ℝ)) (remaining p)) :
    SieveUpper (strictSievePrimes (p:ℝ)) (upperChildSweep z i remaining p) := by
  by_cases h : InSweepBand z i p
  · simp only [upperChildSweep,if_pos h]
    exact (sweep_divided_main_budget hz (by omega) h.1 h.2 (sweep_height_ready hi hlog _)
      (mesh_index_bin hz hp (lt_of_lt_of_le (by decide : 0 < sweepFirstBin) h.1))).2.1
  · simp only [upperChildSweep,if_neg h]
    apply medium_child_sign hz hlog hi hp remaining
    intro h₁ h₂
    apply hr _ h₂
    by_contra! ht
    exact h (mesh_index_in_range hz (by omega) (by decide : 0 < sweepFirstBin)
      (by decide : 0 < Pass145.mediumFirstBin) hp h₁ ht)

theorem sweep_child_remainder {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i p : ℕ} (hi : 3073 ≤ i) (hp : p.Prime) (remaining : ℕ → Finset ℕ → ℚ) :
    (sieveRemainder (strictSievePrimes (p:ℝ)) (upperChildSweep z i remaining p) (fun _ => 2):ℝ) ≤
      sweepChildRemainder z i remaining p := by
  by_cases h : InSweepBand z i p
  · simp only [upperChildSweep,sweepChildRemainder,if_pos h]
    exact (sweep_divided_main_budget hz (by omega) h.1 h.2 (sweep_height_ready hi hlog _) (mesh_index_bin hz hp (lt_of_lt_of_le (by decide : 0 < sweepFirstBin) h.1))).2.2
  · simpa only [upperChildSweep,sweepChildRemainder,if_neg h] using
      medium_child_remainder hz hlog hi hp remaining

theorem certified_lower_interval_sweep {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 3073 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, 6514 ≤ i+k → i+k < sweepFirstBin →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i (sweepFirstBin) ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
        SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        ∑ p ∈ primeBin (meshCut z i (lowerCut i)) z, 2*sweepChildRemainder z i remaining p) ≤
        strictIntervalCount z B L := by
  let C := upperChildSweep z i remaining
  have hm : ∀ k < lowerCut i-i,
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (C p) ≤ upper (i+k-1024) := by
    intro k hk p hp
    exact sweep_child_grid hz hlog hi (show 3073 ≤ i+k by omega)
      (show i+k+1 ≤ 32768 by omega) hp remaining (fun h₁ h₂ => hchild k hk h₁ h₂ p hp)
  have hs : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      SieveUpper (strictSievePrimes (p:ℝ)) (C p) := by
    intro p hp
    exact sweep_child_sign hz hlog hi (mem_primeBin.mp hp).1 remaining (hchildsign p hp)
  have h := certified_lower_interval_terminal hz hlog (show 2048 ≤ i by omega)
    hit htop C hm hs B hc hcard L
  have hr := Finset.sum_le_sum (s:=primeBin (meshCut z i (lowerCut i)) z) (fun p hp =>
    mul_le_mul_of_nonneg_left (sweep_child_remainder hz hlog hi (mem_primeBin.mp hp).1 remaining) (by norm_num : (0:ℝ) ≤ 2))
  exact (sub_le_sub_left (add_le_add_left hr _) _).trans h

private theorem sweep_slab_mass {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 3073 ≤ i) :
    primeBinMass (meshCut z i 13280) (meshCut z i 12288) ≤ 1/6 := by
  let a := meshCut z i 13280
  let b := meshCut z i 12288
  have hab : a ≤ b := meshCut_antitone hz.le i (by decide) (by decide)
  have hi₂ : 2048 ≤ i := by omega
  have ha := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₂ (j:=13280) (by decide) (by decide)))
  have hb := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₂ (j:=12288) (by decide) (by decide)))
  have hl : Real.log (Real.log b)-Real.log (Real.log a) ≤ 13280/12288-1 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 13280/12288)
    rw [Real.log_div (by norm_num) (by norm_num)] at he
    unfold b a
    rw [meshCut_loglog hz (by omega : 0 < i) (by decide : 0 < 12288),
      meshCut_loglog hz (by omega : 0 < i) (by decide : 0 < 13280)]
    norm_num only [Nat.cast_ofNat]
    linarith only [he]
  rw [primeBinMass_eq_difference hab]
  change 2*(primeReciprocalSum b-primeReciprocalSum a) ≤ 1/6
  linarith only [ha.1,hb.2,hl]

/-- The new divided weights have a single numerical cap for the whole added
band. Every child is charged its full divisor norm with the factor of two. -/
theorem sweep_band_remainder_sum {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 3073 ≤ i) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (remaining : ℕ → Finset ℕ → ℚ) :
    (∑ p ∈ P.filter (InSweepBand z i),2*sweepChildRemainder z i remaining p) ≤
      10^63*z^((i:ℝ)/1024)*sieveV z/10^76 := by
  let S := P.filter (InSweepBand z i)
  let L := z^((i:ℝ)/1024)
  have hsub : S ⊆ primeBin (meshCut z i 13280) (meshCut z i 12288) := by
    intro p hp
    obtain ⟨hpS,hs⟩ := Finset.mem_filter.mp hp
    have hbin := mesh_index_bin hz (hP p hpS) (lt_of_lt_of_le (by decide : 0 < sweepFirstBin) hs.1)
    obtain ⟨hprime,hlo,hhi⟩ := mem_primeBin.mp hbin
    have h₁ : 12288 ≤ meshIndex z i p := hs.1
    have h₂ : meshIndex z i p < 13280 := hs.2
    exact mem_primeBin.mpr ⟨hprime,
      (meshCut_antitone hz.le i (show 0 < meshIndex z i p+1 by omega)
        (show meshIndex z i p+1 ≤ 13280 by omega)).trans hlo,
      hhi.trans_le (meshCut_antitone hz.le i (by decide : 0 < 12288) h₁)⟩
  have hm : (∑ p ∈ S,2/(p:ℝ)) ≤ 1/6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sweep_slab_mass hz hlog hi)
  have hpBound : ∀ p ∈ S,
      2*sweepChildRemainder z i remaining p ≤ ((6*10^63)*L*sieveV z/10^76)*(2/(p:ℝ)) := by
    intro p hp
    have hmem := (mem_primeBin.mp (hsub hp))
    have hcoef := density_mesh_coefficient hz hlog (show 2048 ≤ i by omega)
      (by decide : 0 < 13280) (by decide : 13280 ≤ 32768) hmem.2.1
    have hir : (3073:ℝ) ≤ i := by exact_mod_cast hi
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3073) hir 2
    have hl : sieveV p/sieveV z ≤ 20 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)^2)
      norm_num only [Nat.cast_ofNat] at hcoef
      linarith only [hcoef,hs]
    have hV := (div_le_iff₀ (sieveV_pos z)).mp hl
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hmem.1.pos
    have hnon : 0 ≤ dividedLevel z i p := div_nonneg (Real.rpow_nonneg (by linarith) _) hp₀.le
    rw [sweepChildRemainder,if_pos (Finset.mem_filter.mp hp).2]
    calc
      _ ≤ 2*((3*10^62)*dividedLevel z i p*(20*sieveV z)/10^76) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num) hnon)) (by norm_num)) (by norm_num)
      _ = _ := by unfold dividedLevel L; ring
  calc
    _ ≤ ∑ p ∈ S,((6*10^63)*L*sieveV z/10^76)*(2/(p:ℝ)) := Finset.sum_le_sum hpBound
    _ = ((6*10^63)*L*sieveV z/10^76)*(∑ p ∈ S,2/(p:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ((6*10^63)*L*sieveV z/10^76)*(1/6) := mul_le_mul_of_nonneg_left hm
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
        (sieveV_pos z).le) (by norm_num))
    _ ≤ _ := by
      dsimp [L]
      have hnon : 0 ≤ z^((i:ℝ)/1024)*sieveV z :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (sieveV_pos z).le
      linarith only [hnon]


theorem certified_lower_interval_sweep_total {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 3073 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, 6514 ≤ i+k → i+k < sweepFirstBin →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i sweepFirstBin ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
        SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        10^63*z^((i:ℝ)/1024)*sieveV z/10^76 +
        115000000000000000000000*z^((i:ℝ)/1024)*sieveV z/10^40 +
        2000000000000000000000000000*z^((i:ℝ)/1024)*sieveV z/10^40 +
        410000000000*z^((i:ℝ)/1024)*sieveV z/10^24 +
        330000000000*z^((i:ℝ)/1024)*sieveV z/10^24 +
        15*z^((i:ℝ)/1024)*sieveV z/10^18 +
        ∑ p ∈ ((((((primeBin (meshCut z i (lowerCut i)) z).filter (fun p => ¬ InSweepBand z i p)).filter
          (fun p => ¬ InMediumBand z i p)).filter
          (fun p => ¬ InScheduledBand z i p)).filter (fun p => ¬ InRefinedBand z i p)).filter
          (fun p => ¬ InMiddleBand z i p)).filter (fun p => ¬ InEarlyShortBand z i p),
          2*iterateChildRemainder z i remaining p) ≤ strictIntervalCount z B L := by
  let P := primeBin (meshCut z i (lowerCut i)) z
  let W := P.filter (fun p => ¬ InSweepBand z i p)
  let A := W.filter (fun p => ¬ InMediumBand z i p)
  let Q := A.filter (fun p => ¬ InScheduledBand z i p)
  let R := Q.filter (fun p => ¬ InRefinedBand z i p)
  let S := R.filter (fun p => ¬ InMiddleBand z i p)
  let T := S.filter (fun p => ¬ InEarlyShortBand z i p)
  have h := certified_lower_interval_sweep hz hlog hi hit htop remaining hchild hchildsign B hc hcard L
  have hp (p : ℕ) (hP : p ∈ P) : p.Prime := (mem_primeBin.mp hP).1
  have hw (p : ℕ) (hW : p ∈ W) : p.Prime := hp p (Finset.mem_filter.mp hW).1
  have ha (p : ℕ) (hA : p ∈ A) : p.Prime := hw p (Finset.mem_filter.mp hA).1
  have hq (p : ℕ) (hQ : p ∈ Q) : p.Prime := ha p (Finset.mem_filter.mp hQ).1
  have hr (p : ℕ) (hR : p ∈ R) : p.Prime := hq p (Finset.mem_filter.mp hR).1
  have hnew := sweep_band_remainder_sum hz hlog hi P hp remaining
  have h₀ := medium_band_remainder_sum hz hlog hi W hw remaining
  have h₁ := scheduled_band_remainder_sum hz hlog hi A ha remaining
  have h₂ := refined_band_remainder_sum hz hlog hi Q hq remaining
  have h₃ := middle_band_remainder_sum hz hlog hi R hr remaining
  have h₄ := early_short_band_remainder_sum hz hlog hi S
    (fun p hS => hr p (Finset.mem_filter.mp hS).1) remaining
  have splitW := Finset.sum_filter_add_sum_filter_not P (InSweepBand z i)
    (fun p => 2*sweepChildRemainder z i remaining p)
  have splitA := Finset.sum_filter_add_sum_filter_not W (InMediumBand z i)
    (fun p => 2*mediumChildRemainder z i remaining p)
  have splitQ := Finset.sum_filter_add_sum_filter_not A (InScheduledBand z i)
    (fun p => 2*scheduledChildRemainder z i remaining p)
  have splitR := Finset.sum_filter_add_sum_filter_not Q (InRefinedBand z i)
    (fun p => 2*refinedChildRemainder z i remaining p)
  have splitS := Finset.sum_filter_add_sum_filter_not R (InMiddleBand z i)
    (fun p => 2*middleChildRemainder z i remaining p)
  have splitT := Finset.sum_filter_add_sum_filter_not S (InEarlyShortBand z i)
    (fun p => 2*earlyShortRemainder z i remaining p)
  have eqW : (∑ p ∈ W,2*sweepChildRemainder z i remaining p) =
      ∑ p ∈ W,2*mediumChildRemainder z i remaining p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [sweepChildRemainder,if_neg (Finset.mem_filter.mp hp).2]
  have eqA : (∑ p ∈ A,2*mediumChildRemainder z i remaining p) =
      ∑ p ∈ A,2*scheduledChildRemainder z i remaining p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [mediumChildRemainder,if_neg (Finset.mem_filter.mp hp).2]
  have eqQ : (∑ p ∈ Q,2*scheduledChildRemainder z i remaining p) =
      ∑ p ∈ Q,2*refinedChildRemainder z i remaining p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [scheduledChildRemainder,if_neg (Finset.mem_filter.mp hp).2]
  have eqR : (∑ p ∈ R,2*refinedChildRemainder z i remaining p) =
      ∑ p ∈ R,2*middleChildRemainder z i remaining p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [refinedChildRemainder,if_neg (Finset.mem_filter.mp hp).2]
  have eqS : (∑ p ∈ S,2*middleChildRemainder z i remaining p) =
      ∑ p ∈ S,2*earlyShortRemainder z i remaining p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [middleChildRemainder,if_neg (Finset.mem_filter.mp hp).2]
  have eqT : (∑ p ∈ T,2*earlyShortRemainder z i remaining p) =
      ∑ p ∈ T,2*iterateChildRemainder z i remaining p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [earlyShortRemainder,if_neg (Finset.mem_filter.mp hp).2]
  change _ + (∑ p ∈ W,2*sweepChildRemainder z i remaining p) = _ at splitW
  change _ + (∑ p ∈ A,2*mediumChildRemainder z i remaining p) = _ at splitA
  change _ + (∑ p ∈ Q,2*scheduledChildRemainder z i remaining p) = _ at splitQ
  change _ + (∑ p ∈ R,2*refinedChildRemainder z i remaining p) = _ at splitR
  change _ + (∑ p ∈ S,2*middleChildRemainder z i remaining p) = _ at splitS
  change _ + (∑ p ∈ T,2*earlyShortRemainder z i remaining p) = _ at splitT
  rw [eqW,← splitA,eqA,← splitQ,eqQ,← splitR,eqR,← splitS,eqS,← splitT,eqT] at splitW
  simp only [← add_assoc] at splitW
  have hb := add_le_add_right (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hnew h₀) h₁) h₂) h₃) h₄)
    (∑ p ∈ T,2*iterateChildRemainder z i remaining p)
  rw [splitW] at hb
  have hc' := (sub_le_sub_left (add_le_add_left hb _) _).trans h
  simpa only [add_assoc] using hc'

end
end TwinJacobsthal.Pass146
