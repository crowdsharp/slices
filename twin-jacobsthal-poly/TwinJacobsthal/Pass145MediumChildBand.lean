import TwinJacobsthal.Pass145MediumDivided
import TwinJacobsthal.Pass144ScheduledChildBand

namespace TwinJacobsthal.Pass145
open Pass126 Pass127 Pass128 Pass133 Pass137 Pass138 Pass139 Pass140 Pass141 Pass142 Pass143 Pass144 Pass102.DPMesh
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

def InMediumBand (z : ℝ) (i p : ℕ) : Prop :=
  mediumFirstBin ≤ meshIndex z i p ∧ meshIndex z i p < Pass144.scheduledFirstBin i

def upperChildMedium (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) :
    Finset ℕ → ℚ :=
  if InMediumBand z i p then
    let j := meshIndex z i p-1024
    Pass145.scheduledUpper Pass145.plan0 (mediumDepth j) p (j/32)
  else upperChildScheduled z i remaining p

def mediumChildRemainder (z : ℝ) (i : ℕ) (remaining : ℕ → Finset ℕ → ℚ) (p : ℕ) : ℝ :=
  if InMediumBand z i p then
    5600000000000000000000*dividedLevel z i p*sieveV p/10^40
  else scheduledChildRemainder z i remaining p

private theorem medium_slab_mesh_index {z : ℝ} (hz : 1 < z) {i p : ℕ} (hi : 0 < i)
    (hp : p.Prime) (hlo : meshCut z i (Pass144.scheduledFirstBin i) ≤ (p:ℝ)) (hhi : (p:ℝ) < meshCut z i (mediumFirstBin)) :
    InMediumBand z i p := by
  have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hold : 0 < Pass144.scheduledFirstBin i := by have := (scheduled_first_bounds i).1; omega
  have hlo' := (log_scale_above_mesh hz hi hold hlo).2
  have hhi' := Real.log_lt_log hp₀ hhi
  rw [meshCut,Real.log_rpow (by linarith : 0 < z),div_mul_eq_mul_div] at hhi'
  have hpos : 0 < mediumFirstBin := by have := (medium_first_bounds i).1; omega
  have hhi₂ := (lt_div_iff₀ (by exact_mod_cast hpos : (0:ℝ)<(mediumFirstBin:ℝ))).mp hhi'
  have h₁ : mediumFirstBin < ⌈(i:ℝ)*Real.log z/Real.log (p:ℝ)⌉₊ :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ hlp).mpr (by nlinarith only [hhi₂]))
  have h₂ : ⌈(i:ℝ)*Real.log z/Real.log (p:ℝ)⌉₊ ≤ Pass144.scheduledFirstBin i :=
    Nat.ceil_le.mpr ((div_le_iff₀ hlp).mpr hlo')
  unfold InMediumBand meshIndex
  omega

private theorem medium_index_slab {z : ℝ} (hz : 1 < z) {i p : ℕ}
    (hp : p.Prime) (h : InMediumBand z i p) :
    p ∈ primeBin (meshCut z i (meshIndex z i p+1)) (meshCut z i (meshIndex z i p)) := by
  let k := meshIndex z i p
  let r := (i:ℝ)*Real.log z/Real.log (p:ℝ)
  have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hk : 0 < k := by have := h.1; have := (medium_first_bounds i).1; omega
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


theorem medium_child_grid {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : 3073 ≤ k) (hku : k+1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k))
    (remaining : ℕ → Finset ℕ → ℚ)
    (hr : 6514 ≤ k → k < mediumFirstBin → scaledMain D p (remaining p) ≤ upper (k-1024)) :
    scaledMain D p (upperChildMedium z i remaining p) ≤ upper (k-1024) := by
  have hidx := fine_index_eq hz (show 0 < i by omega) (show 0 < k by omega) hp
  by_cases ht : mediumFirstBin ≤ k ∧ k < Pass144.scheduledFirstBin i
  · have hs : InMediumBand z i p := by simpa only [InMediumBand,hidx] using ht
    simpa only [upperChildMedium,if_pos hs,hidx] using
      (medium_divided_main_budget hz (medium_height_ready hlog _) hi ht.1 ht.2 hp).1
  · have hs : ¬ InMediumBand z i p := by simpa only [InMediumBand,hidx] using ht
    simp only [upperChildMedium,if_neg hs]
    exact scheduled_child_grid hz hlog hi hk hku hp remaining (fun h₁ h₂ => hr h₁ (by omega))

theorem medium_child_sign {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i p : ℕ} (hi : 3073 ≤ i) (hp : p.Prime) (remaining : ℕ → Finset ℕ → ℚ)
    (hr : meshCut z i (mediumFirstBin) ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
      SieveUpper (strictSievePrimes (p:ℝ)) (remaining p)) :
    SieveUpper (strictSievePrimes (p:ℝ)) (upperChildMedium z i remaining p) := by
  by_cases h : InMediumBand z i p
  · simp only [upperChildMedium,if_pos h]
    exact (medium_divided_main_budget hz (medium_height_ready hlog _) hi h.1 h.2
      (medium_index_slab hz hp h)).2.1
  · simp only [upperChildMedium,if_neg h]
    apply scheduled_child_sign hz hlog hi hp remaining
    intro h₁ h₂
    apply hr _ h₂
    by_contra! ht
    exact h (medium_slab_mesh_index hz (by omega) hp h₁ ht)

theorem medium_child_remainder {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i p : ℕ} (hi : 3073 ≤ i) (hp : p.Prime) (remaining : ℕ → Finset ℕ → ℚ) :
    (sieveRemainder (strictSievePrimes (p:ℝ)) (upperChildMedium z i remaining p) (fun _ => 2):ℝ) ≤
      mediumChildRemainder z i remaining p := by
  by_cases h : InMediumBand z i p
  · simp only [upperChildMedium,mediumChildRemainder,if_pos h]
    exact (medium_divided_main_budget hz (medium_height_ready hlog _) hi h.1 h.2 (medium_index_slab hz hp h)).2.2
  · simpa only [upperChildMedium,mediumChildRemainder,if_neg h] using
      scheduled_child_remainder hz hlog hi hp remaining

theorem certified_lower_interval_medium {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 3073 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, 6514 ≤ i+k → i+k < mediumFirstBin →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i (mediumFirstBin) ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
        SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        ∑ p ∈ primeBin (meshCut z i (lowerCut i)) z, 2*mediumChildRemainder z i remaining p) ≤
        strictIntervalCount z B L := by
  let C := upperChildMedium z i remaining
  have hm : ∀ k < lowerCut i-i,
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (C p) ≤ upper (i+k-1024) := by
    intro k hk p hp
    exact medium_child_grid hz hlog hi (show 3073 ≤ i+k by omega)
      (show i+k+1 ≤ 32768 by omega) hp remaining (fun h₁ h₂ => hchild k hk h₁ h₂ p hp)
  have hs : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      SieveUpper (strictSievePrimes (p:ℝ)) (C p) := by
    intro p hp
    exact medium_child_sign hz hlog hi (mem_primeBin.mp hp).1 remaining (hchildsign p hp)
  have h := certified_lower_interval_terminal hz hlog (show 2048 ≤ i by omega)
    hit htop C hm hs B hc hcard L
  have hr := Finset.sum_le_sum (s:=primeBin (meshCut z i (lowerCut i)) z) (fun p hp =>
    mul_le_mul_of_nonneg_left (medium_child_remainder hz hlog hi (mem_primeBin.mp hp).1 remaining) (by norm_num : (0:ℝ) ≤ 2))
  exact (sub_le_sub_left (add_le_add_left hr _) _).trans h

private theorem medium_slab_mass {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 3073 ≤ i) :
    primeBinMass (meshCut z i 16992) (meshCut z i 13280) ≤ 3/5 := by
  let a := meshCut z i 16992
  let b := meshCut z i 13280
  have hab : a ≤ b := meshCut_antitone hz.le i (by decide) (by decide)
  have hi₂ : 2048 ≤ i := by omega
  have ha := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₂ (j:=16992) (by decide) (by decide)))
  have hb := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₂ (j:=13280) (by decide) (by decide)))
  have hl : Real.log (Real.log b)-Real.log (Real.log a) ≤ 16992/13280-1 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16992/13280)
    rw [Real.log_div (by norm_num) (by norm_num)] at he
    unfold b a
    rw [meshCut_loglog hz (by omega : 0 < i) (by decide : 0 < 13280),
      meshCut_loglog hz (by omega : 0 < i) (by decide : 0 < 16992)]
    norm_num only [Nat.cast_ofNat]
    linarith only [he]
  rw [primeBinMass_eq_difference hab]
  change 2*(primeReciprocalSum b-primeReciprocalSum a) ≤ 3/5
  linarith only [ha.1,hb.2,hl]

/-- The new divided weights have a single numerical cap for the whole added
band. Every child is charged its full divisor norm with the factor of two. -/
theorem medium_band_remainder_sum {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 3073 ≤ i) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (remaining : ℕ → Finset ℕ → ℚ) :
    (∑ p ∈ P.filter (InMediumBand z i),2*mediumChildRemainder z i remaining p) ≤
      115000000000000000000000*z^((i:ℝ)/1024)*sieveV z/10^40 := by
  let S := P.filter (InMediumBand z i)
  let L := z^((i:ℝ)/1024)
  have hsub : S ⊆ primeBin (meshCut z i 16992) (meshCut z i 13280) := by
    intro p hp
    obtain ⟨hpS,hs⟩ := Finset.mem_filter.mp hp
    have hbin := medium_index_slab hz (hP p hpS) hs
    obtain ⟨hprime,hlo,hhi⟩ := mem_primeBin.mp hbin
    have h₁ := (medium_first_bounds i).1.trans hs.1
    have h₂ := hs.2.trans_le (scheduled_first_upper i)
    exact mem_primeBin.mpr ⟨hprime,
      (meshCut_antitone hz.le i (show 0 < meshIndex z i p+1 by omega)
        (show meshIndex z i p+1 ≤ 16992 by omega)).trans hlo,
      hhi.trans_le (meshCut_antitone hz.le i (by decide : 0 < 13280) h₁)⟩
  have hm : (∑ p ∈ S,2/(p:ℝ)) ≤ 3/5 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (medium_slab_mass hz hlog hi)
  have hpBound : ∀ p ∈ S,
      2*mediumChildRemainder z i remaining p ≤ (190400000000000000000000*L*sieveV z/10^40)*(2/(p:ℝ)) := by
    intro p hp
    have hmem := (mem_primeBin.mp (hsub hp))
    have hcoef := density_mesh_coefficient hz hlog (show 2048 ≤ i by omega)
      (by decide : 0 < 16992) (by decide : 16992 ≤ 32768) hmem.2.1
    have hir : (3073:ℝ) ≤ i := by exact_mod_cast hi
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3073) hir 2
    have hl : sieveV p/sieveV z ≤ 34 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)^2)
      norm_num only [Nat.cast_ofNat] at hcoef
      linarith only [hcoef,hs]
    have hV := (div_le_iff₀ (sieveV_pos z)).mp hl
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hmem.1.pos
    have hnon : 0 ≤ dividedLevel z i p := div_nonneg (Real.rpow_nonneg (by linarith) _) hp₀.le
    rw [mediumChildRemainder,if_pos (Finset.mem_filter.mp hp).2]
    calc
      _ ≤ 2*(5600000000000000000000*dividedLevel z i p*(34*sieveV z)/10^40) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num) hnon)) (by norm_num)) (by norm_num)
      _ = _ := by unfold dividedLevel L; ring
  calc
    _ ≤ ∑ p ∈ S,(190400000000000000000000*L*sieveV z/10^40)*(2/(p:ℝ)) := Finset.sum_le_sum hpBound
    _ = (190400000000000000000000*L*sieveV z/10^40)*(∑ p ∈ S,2/(p:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (190400000000000000000000*L*sieveV z/10^40)*(3/5) := mul_le_mul_of_nonneg_left hm
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
        (sieveV_pos z).le) (by norm_num))
    _ ≤ _ := by
      dsimp [L]
      have hnon : 0 ≤ z^((i:ℝ)/1024)*sieveV z :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (sieveV_pos z).le
      linarith only [hnon]


theorem certified_lower_interval_medium_total {z : ℝ} (hz : 1 < z)
    (hlog : 9600016 ≤ Real.log z) {i : ℕ} (hi : 3073 ≤ i) (hit : i < 32256)
    (htop : lowerCut i = 32256) (remaining : ℕ → Finset ℕ → ℚ)
    (hchild : ∀ k < lowerCut i-i, 6514 ≤ i+k → i+k < mediumFirstBin →
      ∀ p ∈ primeBin (meshCut z i (i+k+1)) (meshCut z i (i+k)),
        scaledMain D p (remaining p) ≤ upper (i+k-1024))
    (hchildsign : ∀ p ∈ primeBin (meshCut z i (lowerCut i)) z,
      meshCut z i mediumFirstBin ≤ (p:ℝ) → (p:ℝ) < meshCut z i 6514 →
        SieveUpper (strictSievePrimes (p:ℝ)) (remaining p))
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveV z*((lower i:ℝ)/D)) -
      (Pass112.remainderEnvelope (meshCut z i (lowerCut i)) 15 +
        115000000000000000000000*z^((i:ℝ)/1024)*sieveV z/10^40 +
        2000000000000000000000000000*z^((i:ℝ)/1024)*sieveV z/10^40 +
        410000000000*z^((i:ℝ)/1024)*sieveV z/10^24 +
        330000000000*z^((i:ℝ)/1024)*sieveV z/10^24 +
        15*z^((i:ℝ)/1024)*sieveV z/10^18 +
        ∑ p ∈ (((((primeBin (meshCut z i (lowerCut i)) z).filter (fun p => ¬ InMediumBand z i p)).filter
          (fun p => ¬ InScheduledBand z i p)).filter (fun p => ¬ InRefinedBand z i p)).filter
          (fun p => ¬ InMiddleBand z i p)).filter (fun p => ¬ InEarlyShortBand z i p),
          2*iterateChildRemainder z i remaining p) ≤ strictIntervalCount z B L := by
  let P := primeBin (meshCut z i (lowerCut i)) z
  let A := P.filter (fun p => ¬ InMediumBand z i p)
  let Q := A.filter (fun p => ¬ InScheduledBand z i p)
  let R := Q.filter (fun p => ¬ InRefinedBand z i p)
  let S := R.filter (fun p => ¬ InMiddleBand z i p)
  let T := S.filter (fun p => ¬ InEarlyShortBand z i p)
  have h := certified_lower_interval_medium hz hlog hi hit htop remaining hchild hchildsign B hc hcard L
  have hp (p : ℕ) (hP : p ∈ P) : p.Prime := (mem_primeBin.mp hP).1
  have ha (p : ℕ) (hA : p ∈ A) : p.Prime := hp p (Finset.mem_filter.mp hA).1
  have hq (p : ℕ) (hQ : p ∈ Q) : p.Prime := ha p (Finset.mem_filter.mp hQ).1
  have hr (p : ℕ) (hR : p ∈ R) : p.Prime := hq p (Finset.mem_filter.mp hR).1
  have h₀ := medium_band_remainder_sum hz hlog hi P hp remaining
  have h₁ := scheduled_band_remainder_sum hz hlog hi A ha remaining
  have h₂ := refined_band_remainder_sum hz hlog hi Q hq remaining
  have h₃ := middle_band_remainder_sum hz hlog hi R hr remaining
  have h₄ := early_short_band_remainder_sum hz hlog hi S
    (fun p hS => hr p (Finset.mem_filter.mp hS).1) remaining
  have splitA := Finset.sum_filter_add_sum_filter_not P (InMediumBand z i)
    (fun p => 2*mediumChildRemainder z i remaining p)
  have splitQ := Finset.sum_filter_add_sum_filter_not A (InScheduledBand z i)
    (fun p => 2*scheduledChildRemainder z i remaining p)
  have splitR := Finset.sum_filter_add_sum_filter_not Q (InRefinedBand z i)
    (fun p => 2*refinedChildRemainder z i remaining p)
  have splitS := Finset.sum_filter_add_sum_filter_not R (InMiddleBand z i)
    (fun p => 2*middleChildRemainder z i remaining p)
  have splitT := Finset.sum_filter_add_sum_filter_not S (InEarlyShortBand z i)
    (fun p => 2*earlyShortRemainder z i remaining p)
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
  change _ + (∑ p ∈ A,2*mediumChildRemainder z i remaining p) = _ at splitA
  change _ + (∑ p ∈ Q,2*scheduledChildRemainder z i remaining p) = _ at splitQ
  change _ + (∑ p ∈ R,2*refinedChildRemainder z i remaining p) = _ at splitR
  change _ + (∑ p ∈ S,2*middleChildRemainder z i remaining p) = _ at splitS
  change _ + (∑ p ∈ T,2*earlyShortRemainder z i remaining p) = _ at splitT
  rw [eqA,← splitQ,eqQ,← splitR,eqR,← splitS,eqS,← splitT,eqT] at splitA
  simp only [← add_assoc] at splitA
  have hb := add_le_add_right (add_le_add (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃) h₄)
    (∑ p ∈ T,2*iterateChildRemainder z i remaining p)
  rw [splitA] at hb
  have hc' := (sub_le_sub_left (add_le_add_left hb _) _).trans h
  simpa only [add_assoc] using hc'

end
end TwinJacobsthal.Pass145
