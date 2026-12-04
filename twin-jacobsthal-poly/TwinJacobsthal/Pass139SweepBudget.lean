import TwinJacobsthal.Pass139TwoSweeps

namespace TwinJacobsthal.Pass139
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

def fullNorm (z : ℝ) (w : Finset ℕ → ℚ) : ℝ :=
  (sieveRemainder (strictSievePrimes z) w (fun _ => 2):ℝ)

theorem full_primeChain_norm {a z : ℝ} (ha : 5 ≤ a) (haz : a ≤ z)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ) :
    fullNorm z (primeChain a z anchor child) =
      fullNorm a anchor+∑ p ∈ primeBin a z,2*fullNorm p (child p) := by
  unfold fullNorm
  rw [sieveRemainder_eq_nontrivial, sieveRemainder_eq_nontrivial (strictSievePrimes a)]
  push_cast only [Rat.cast_add]
  rw [primeChain_remainder ha haz, show primeChain a z anchor child ∅=anchor ∅ from
    buchstabChain_empty_coefficient (primeSweep a z) anchor child]
  unfold chainRemainder
  ring

private theorem log_block_cut {z : ℝ} (hz : 0 < z) {i b : ℕ} (hb : 0 < b) :
    Real.log (blockCut z i b) = (i:ℝ)*Real.log z/(b:ℝ) := by
  unfold blockCut meshCut
  rw [Real.log_rpow hz]
  push_cast
  have hb₀ : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [hb₀]
  <;> ring

private theorem slope_decay_sq {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z) :
    Real.exp (-(Real.log z/500)) ≤ (sieveV z)^2/10^12 := by
  let u := Real.log z/500
  have hu : (2200:ℝ) ≤ u := by dsimp [u]; linarith
  have hu₀ : 0 < u := by linarith
  have hz₀ : 0 < z := by linarith
  have hz19 : (19:ℝ) ≤ z := by
    have hex : Real.exp 6000 ≤ z := (Real.le_log_iff_exp_le hz₀).mp (by linarith)
    linarith [Real.add_one_le_exp (6000:ℝ)]
  have hV₁ : 2 ≤ sieveV z*(Real.log z)^2 := by
    linarith only [(Pass100.lower_both_global hz19).1]
  have hV₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hV₁ 2
  have hV : 4 ≤ (sieveV z)^2*(Real.log z)^4 := by nlinarith only [hV₂]
  have hs := Real.pow_div_factorial_le_exp u hu₀.le 16
  have hpoly : (500:ℝ)^4*(Nat.factorial 16:ℕ) ≤ (4/10^12)*u^12 :=
    (by norm_num [Nat.factorial] : (500:ℝ)^4*(Nat.factorial 16:ℕ) ≤ (4/10^12)*2200^12).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu 12) (by norm_num))
  have hx : (Real.log z)^4 ≤ (4/10^12)*Real.exp u := by
    have he : Real.log z=500*u := by unfold u; ring
    calc
      _ = (500*u)^4 := congrArg (fun v : ℝ => v^4) he
      _ ≤ ((4/10^12)*u^16)/(Nat.factorial 16:ℕ) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<(Nat.factorial 16:ℕ))).mpr
        calc
          _ = ((500:ℝ)^4*(Nat.factorial 16:ℕ))*u^4 := by ring
          _ ≤ ((4/10^12)*u^12)*u^4 := mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ = _ := by ring
      _ = (4/10^12)*(u^16/(Nat.factorial 16:ℕ)) := mul_div_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  have hdecay : (Real.log z)^4*Real.exp (-u) ≤ 4/10^12 := by
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos u)).mpr hx
  change Real.exp (-u) ≤ (sieveV z)^2/10^12
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Real.log z)^4)
  nlinarith only [hV,hdecay]

private theorem one_le_root_scale {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z)
    {i : ℕ} (hi : 32 ≤ i) :
    1 ≤ z^((i:ℝ)/32)*sieveV z/10^9 := by
  have hz₀ : 0 < z := by linarith
  have hz19 : 19 ≤ z := by
    have hex : Real.exp 6000 ≤ z := (Real.le_log_iff_exp_le hz₀).mp (by linarith)
    linarith [Real.add_one_le_exp (6000:ℝ)]
  have hV := (Pass100.lower_both_global hz19).1
  have hL : 0 < Real.log z := Real.log_pos hz
  have hir : (32:ℝ) ≤ i := by exact_mod_cast hi
  have hpow : z ≤ z^((i:ℝ)/32) := by
    nth_rw 1 [←Real.rpow_one z]
    apply Real.rpow_le_rpow_of_exponent_le hz.le
    linarith
  have he := Real.pow_div_factorial_le_exp (Real.log z) hL.le 4
  rw [Real.exp_log hz₀] at he
  norm_num [Nat.factorial] at he
  have hL₂ : (1125000:ℝ)^2 ≤ (Real.log z)^2 := pow_le_pow_left₀ (by norm_num) hlog 2
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^9)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  calc
    _ ≤ (Real.log z)^4/12 := by nlinarith only [mul_le_mul_of_nonneg_right hL₂ (sq_nonneg (Real.log z))]
    _ ≤ 2*z := by linarith only [he]
    _ ≤ z*(sieveV z*(Real.log z)^2) := by
      rw [mul_comm 2 z]
      exact mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ sieveV z*(Real.log z)^2 by linarith only [hV]) hz₀.le
    _ ≤ z^((i:ℝ)/32)*sieveV z*(Real.log z)^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (sieveV_pos _).le (sq_nonneg _))

private theorem block_sample_bounds {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z)
    {i a : ℕ} {p : ℝ} (hi : 0 < i) (ha : 0 < a) (hr : a ≤ 2*i)
    (hp₀ : 0 < (p:ℝ)) (hlo : blockCut z i a ≤ (p:ℝ)) (hhi : (p:ℝ) ≤ z) :
    (p:ℝ)^(-(1/250):ℝ)/sieveV p ≤ sieveV z/10^12 := by
  have hl := (log_scale_above_mesh hz (show 0 < 32*i by omega) (show 0 < 32*a by omega) hlo)
  have hrat : (a:ℝ) ≤ 2*i := by exact_mod_cast hr
  have hr' := mul_le_mul_of_nonneg_right hrat hl.1.le
  have hlogp : Real.log z ≤ 2*Real.log p := by
    push_cast at hl
    have hh : (i:ℝ)*Real.log z ≤ (i:ℝ)*(2*Real.log p) := by nlinarith only [hl.2,hr']
    exact le_of_mul_le_mul_left hh (by exact_mod_cast hi)
  have hex : (p:ℝ)^(-(1/250):ℝ) ≤ Real.exp (-(Real.log z/500)) := by
    rw [Real.rpow_def_of_pos hp₀]
    apply Real.exp_le_exp.mpr
    linarith only [hlogp]
  have hV := sieveV_antitone hhi
  apply (div_le_iff₀ (sieveV_pos _)).mpr
  refine (hex.trans (slope_decay_sq hz hlog)).trans ?_
  have hm := mul_le_mul_of_nonneg_left hV (div_nonneg (sieveV_pos z).le (by norm_num : (0:ℝ) ≤ 10^12))
  nlinarith only [hm]

private theorem whole_sweep_mass {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 0 < i)
    (ha : i ≤ a) (hlarge : Real.exp 600000+1 ≤ blockCut z i a) :
    primeBinMass (blockCut z i a) z ≤ 2*((a:ℝ)/i-1)+2/125000 := by
  let c := blockCut z i a
  have hcz : c ≤ z := blockCut_le_root hz.le hi ha
  have hex := Real.exp_le_exp.mpr (by norm_num : (208000:ℝ) ≤ 600000)
  have hc := abs_le.mp (stored_allowance_after (by linarith only [hex,hlarge] :
    Real.exp 208000+1 ≤ c))
  have hz' := abs_le.mp (stored_allowance_after (by linarith only [hex,hlarge,hcz] :
    Real.exp 208000+1 ≤ z))
  have hi₀ : (0:ℝ) < i := by exact_mod_cast hi
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hl : Real.log (Real.log z)-Real.log (Real.log c) ≤ (a:ℝ)/i-1 := by
    have he := Real.log_le_sub_one_of_pos (div_pos ha₀ hi₀)
    rw [Real.log_div ha₀.ne' hi₀.ne'] at he
    have hd : Real.log (Real.log c) =
        Real.log (Real.log z)+Real.log i-Real.log a := by
      rw [log_block_cut (by linarith : 0 < z) (show 0 < a by omega),
        Real.log_div (mul_ne_zero hi₀.ne' (Real.log_pos hz).ne') ha₀.ne',
        Real.log_mul hi₀.ne' (Real.log_pos hz).ne']
      ring
    rw [hd]
    linarith only [he]
  rw [primeBinMass_eq_difference hcz]
  change 2*(primeReciprocalSum z-primeReciprocalSum c) ≤ _
  linarith only [hz'.2,hc.1,hl]

private theorem lower_anchor_full {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z)
    {i : ℕ} (hi : 549 ≤ i) (ht : i ≤ 1008) (ha : 19 ≤ blockCut z i 1008) :
    fullNorm (blockCut z i 1008) (terminalLower (blockCut z i 1008) ha).weights ≤
      5*z^((i:ℝ)/32)*sieveV z/10^9 := by
  let a := blockCut z i 1008
  let L := z^((i:ℝ)/32)
  have hL₀ : 0 ≤ L := Real.rpow_nonneg (by linarith : 0 ≤ z) _
  have hlarge : Real.exp 600000+1 ≤ a := lower_sweep_cutoff hz hlog hi
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have hav : sieveV a ≤ 4*sieveV z := by
    have h := density_ratio_large hlarge (hlarge.trans haz)
    have hratio : Real.log z/Real.log a ≤ 1008/549 := by
      rw [log_block_cut (by linarith : 0 < z) (by decide : 0 < 1008)]
      have hi₀ : (549:ℝ) ≤ i := by exact_mod_cast hi
      have hs : Real.log z / ((i:ℝ)*Real.log z/1008) = 1008/i := by
        field_simp [(Real.log_pos hz).ne',show (i:ℝ)≠0 by linarith]
        ring
      norm_num only [Nat.cast_ofNat] at hs ⊢
      rw [hs]
      convert div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1008) (by norm_num) hi₀ using 1 <;> norm_num
    have hp : 0 ≤ Real.log z/Real.log a := by
      exact div_nonneg (Real.log_pos hz).le (Real.log_pos (by linarith : 1 < a)).le
    have hv := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hratio 2)
      (by norm_num : (0:ℝ) ≤ 125001/125000))
    apply (div_le_iff₀ (sieveV_pos z)).mp
    linarith only [h,hv]
  have hrel := terminal_remainder_relative
    ((Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 600000)).trans
      (show Real.exp 600000 ≤ a by linarith))
  have hpow : a^(63/2:ℝ)=L := by
    unfold a L blockCut meshCut
    rw [← Real.rpow_mul (by linarith : 0 ≤ z)]
    congr 1
    push_cast
    ring
  rw [hpow] at hrel
  have habs : |(terminalLower a ha).weights ∅| ≤ 1 := by
    rcases (terminalLower a ha).certificate.root_coefficient with h|h <;> simp [h]
  have huv := one_le_root_scale hz hlog (show 32 ≤ i by omega)
  have hvm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hav hL₀) (by norm_num : (0:ℝ) ≤ 10^9)
  change fullNorm a (terminalLower a ha).weights ≤ 5*L*sieveV z/10^9
  unfold fullNorm
  rw [sieveRemainder_eq_nontrivial]
  push_cast only [Rat.cast_add]
  have hr : (|(terminalLower a ha).weights ∅|:ℚ) ≤ 1 := habs
  have hr' : ((|(terminalLower a ha).weights ∅|:ℚ):ℝ) ≤ 1 := by exact_mod_cast hr
  change _ ≤ 5*z^((i:ℝ)/32)*sieveV z/10^9
  have hterminal := terminal_lower_root_remainder ha
  dsimp [L] at hrel hvm
  linarith only [hterminal,hrel,hvm,huv,hr']

theorem lower_sweep_full_budget {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z)
    {i : ℕ} (hi : 549 ≤ i) (ht : i ≤ 1008) :
    fullNorm z (lowerSweep z i) ≤ 6*z^((i:ℝ)/32)*sieveV z/10^9 := by
  let a := blockCut z i 1008
  let L := z^((i:ℝ)/32)
  have hL₀ : 0 ≤ L := Real.rpow_nonneg (by linarith : 0 ≤ z) _
  have hlarge : Real.exp 600000+1 ≤ a := lower_sweep_cutoff hz hlog hi
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have he : lowerSweep z i=primeChain a z (terminalLower a ha).weights (lowerSweepChild z i) := by
    simp only [lowerSweep,a,dif_pos ha]
  have hm := whole_sweep_mass hz (show 0 < i by omega) ht hlarge
  have hi₀ : (549:ℝ) ≤ i := by exact_mod_cast hi
  have hmass : primeBinMass a z ≤ 2 := by
    have hf := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1008) (by norm_num) hi₀
    norm_num only [Nat.cast_ofNat] at hm
    linarith only [hm,hf]
  have hpBound : ∀ p ∈ primeBin a z,
      fullNorm p (lowerSweepChild z i p) ≤ (L*sieveV z/10^12)/(p:ℝ) := by
    intro p hp
    have hs := (mem_primeBin.mp hp)
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hs.1.pos
    have hp₁ : (1:ℝ) < p := by exact_mod_cast hs.1.one_lt
    have he : blockCut z i i=z := by
      unfold blockCut meshCut
      rw [div_self (by exact_mod_cast (show 32*i ≠ 0 by omega)),Real.rpow_one]
    rw [← he] at hp
    obtain ⟨b,hbi,hbt,hpb⟩ := block_bin_cover hz.le (show 0 < i by omega) ht hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hpb
    have hL : (p:ℝ)^(((b-32:ℕ):ℝ)/32) ≤ L/(p:ℝ) := by
      have h := block_child_level hz (show 0 < i by omega) (show 32 ≤ b by omega) hpb
      unfold dividedLevel at h
      dsimp [L]
      push_cast at h
      convert h using 1
      congr 1
      ring
    let lv := shortLevel p (b-32)
    have hv : 1 ≤ lv := by
      unfold lv shortLevel
      have h : (517:ℝ) ≤ ((b-32:ℕ):ℝ) := by exact_mod_cast (show 517 ≤ b-32 by omega)
      exact Real.one_le_rpow hp₁.le (by linarith)
    have hshort : lv ≤ (L/(p:ℝ))*(p:ℝ)^(-(1/250):ℝ) := by
      unfold lv shortLevel
      rw [sub_eq_add_neg,Real.rpow_add hp₀]
      exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hp₀.le _)
    have hV := block_sample_bounds hz hlog (show 0 < i by omega) (by decide : 0 < 1008)
      (show 1008 ≤ 2*i by omega) hp₀ hs.2.1 hs.2.2.le
    simp only [lowerSweepChild,hidx]
    change fullNorm p (strictSeed p lv).upper.weights ≤ _
    calc
      _ ≤ ((strictSeed p lv).upper.budget:ℝ) := Rat.cast_le.mpr (strictSeed p lv).upper.remainder_le
      _ ≤ lv/sieveV p := by simpa only [max_eq_right hv] using strictSeed_full_budget_le p lv
      _ ≤ (L/(p:ℝ))*((p:ℝ)^(-(1/250):ℝ)/sieveV p) := by
        rw [←mul_div_assoc]
        exact div_le_div_of_nonneg_right hshort (sieveV_pos _).le
      _ ≤ (L/(p:ℝ))*(sieveV z/10^12) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := by ring
  rw [he,full_primeChain_norm (show 5 ≤ a by linarith) haz]
  have hsum : (∑ p ∈ primeBin a z,2*fullNorm p (lowerSweepChild z i p)) ≤
      2*(L*sieveV z/10^12) := by
    calc
      _ ≤ ∑ p ∈ primeBin a z,2*((L*sieveV z/10^12)/(p:ℝ)) :=
        Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hpBound p hp) (by norm_num))
      _ = (L*sieveV z/10^12)*primeBinMass a z := by
        rw [primeBinMass,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hmass (div_nonneg (mul_nonneg hL₀ (sieveV_pos z).le) (by norm_num))
  have hbase : fullNorm a (terminalLower a ha).weights ≤ 5*L*sieveV z/10^9 := lower_anchor_full hz hlog hi ht ha
  change _ ≤ 6*L*sieveV z/10^9
  linarith only [hbase,hsum,mul_nonneg hL₀ (sieveV_pos z).le]

private theorem upper_band_density {z p : ℝ} (hz : 1 < z) {i : ℕ} (hi : 581 ≤ i)
    (ha : Real.exp 600000+1 ≤ blockCut z i 688)
    (hp : blockCut z i 688 ≤ p) (hpz : p ≤ z) : sieveV p ≤ 2*sieveV z := by
  have hl := log_scale_above_mesh hz (show 0 < 32*i by omega) (by decide : 0 < 32*688) hp
  have hV := density_ratio_large (ha.trans hp) ((ha.trans hp).trans hpz)
  have hi' : (581:ℝ) ≤ i := by exact_mod_cast hi
  have hLi := mul_le_mul_of_nonneg_right hi' (Real.log_pos hz).le
  push_cast at hl
  have hratio : Real.log z/Real.log p ≤ 688/581 := by
    apply (div_le_iff₀ hl.1).mpr
    linarith only [hl.2,hLi]
  have hp₀ : 0 ≤ Real.log z/Real.log p := div_nonneg (Real.log_pos hz).le hl.1.le
  have hnum := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₀ hratio 2)
    (by norm_num : (0:ℝ) ≤ 125001/125000)
  apply (div_le_iff₀ (sieveV_pos _)).mp
  linarith only [hV,hnum]

/-- Full upper-sweep remainder, including the empty coefficient and
both levels of child budgets. -/
theorem upper_sweep_full_budget {z : ℝ} (hz : 1 < z) (hlog : 1340000 ≤ Real.log z)
    {i : ℕ} (hi : 581 ≤ i) (ht : i ≤ 688) :
    fullNorm z (upperSweep z i) ≤ 13*z^((i:ℝ)/32)*sieveV z/10^9 := by
  let a := blockCut z i 688
  let L := z^((i:ℝ)/32)
  have hL₀ : 0 ≤ L := Real.rpow_nonneg (by linarith : 0 ≤ z) _
  have ha := upper_sweep_cutoff hz hlog hi
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have ha₀ : 0 < a := (Real.exp_pos _).trans_le ha
  have ha₁ : 1 < a := by linarith [Real.add_one_le_exp (1125000:ℝ)]
  have hbig : Real.exp 600000+1 ≤ a := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
    rw [← Real.exp_add] at he
    norm_num at he
    linarith [Real.exp_le_exp.mpr (by norm_num : (600001:ℝ) ≤ 1125000),
      Real.one_le_exp (by norm_num : (0:ℝ) ≤ 600000)]
  have hm := whole_sweep_mass hz (show 0 < i by omega) ht hbig
  have hi₀ : (581:ℝ) ≤ i := by exact_mod_cast hi
  have hmass : primeBinMass a z ≤ 1 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 688) (by norm_num) hi₀
    norm_num only [Nat.cast_ofNat] at hm
    linarith only [hm,h]
  have haL : a^((688:ℝ)/32)=L := by
    unfold a L blockCut meshCut
    rw [← Real.rpow_mul (by linarith : 0 ≤ z)]
    congr 1
    push_cast
    ring
  have haS : shortLevel a 688 = L*a^(-(1/250):ℝ) := by
    change a^((688:ℝ)/32-1/250)=_
    rw [sub_eq_add_neg,Real.rpow_add ha₀,haL]
  have hAnchor : fullNorm a (upperSweepAnchor z i) ≤ L*sieveV z/10^12 := by
    change fullNorm a (strictSeed a (shortLevel a 688)).upper.weights ≤ _
    have hlevel : 1 ≤ shortLevel a 688 := by
      unfold shortLevel
      exact Real.one_le_rpow ha₁.le (by norm_num)
    have hbound := block_sample_bounds hz (by linarith : 1125000 ≤ Real.log z) (show 0 < i by omega)
      (by decide : 0 < 688) (show 688 ≤ 2*i by omega) ha₀ (le_refl a) haz
    calc
      _ ≤ ((strictSeed a (shortLevel a 688)).upper.budget:ℝ) :=
        Rat.cast_le.mpr (strictSeed a (shortLevel a 688)).upper.remainder_le
      _ ≤ shortLevel a 688/sieveV a := by
        simpa only [max_eq_right hlevel] using strictSeed_full_budget_le a (shortLevel a 688)
      _ ≤ _ := by
        rw [haS,mul_div_assoc,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hbound hL₀
  have hpBound : ∀ p ∈ primeBin a z,
      fullNorm p (upperSweepChild z i p) ≤ (12*L*sieveV z/10^9)/(p:ℝ) := by
    intro p hp
    have hs := mem_primeBin.mp hp
    have hp₀ : (0:ℝ) < p := (Real.exp_pos _).trans_le (ha.trans hs.2.1)
    have hp₁ : (1:ℝ) < p := ha₁.trans_le hs.2.1
    have hpl := (Real.le_log_iff_exp_le hp₀).mpr (ha.trans hs.2.1)
    have he : blockCut z i i=z := by
      unfold blockCut meshCut
      rw [div_self (by exact_mod_cast (show 32*i ≠ 0 by omega)),Real.rpow_one]
    rw [← he] at hp
    obtain ⟨b,hbi,hbt,hpb⟩ := block_bin_cover hz.le (show 0 < i by omega) ht hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hpb
    have hb := lower_sweep_full_budget hp₁ hpl (i:=b-32) (by omega) (by omega)
    have hL : (p:ℝ)^(((b-32:ℕ):ℝ)/32) ≤ L/(p:ℝ) := by
      have h := block_child_level hz (show 0 < i by omega) (show 32 ≤ b by omega) hpb
      unfold dividedLevel at h
      dsimp [L]
      push_cast at h
      convert h using 1
      congr 1
      ring
    have hpV := upper_band_density hz hi hbig hs.2.1 hs.2.2.le
    simp only [upperSweepChild,hidx]
    apply hb.trans
    have hg := mul_le_mul hL hpV (sieveV_pos _).le (div_nonneg hL₀ hp₀.le)
    have hh := mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 6/10^9)
    convert hh using 1 <;> ring
  change fullNorm z (primeChain a z (upperSweepAnchor z i) (upperSweepChild z i)) ≤ _
  rw [full_primeChain_norm (show 5 ≤ a by linarith [ha,Real.add_one_le_exp (1125000:ℝ)]) haz]
  have hsum : (∑ p ∈ primeBin a z,2*fullNorm p (upperSweepChild z i p)) ≤ 12*L*sieveV z/10^9 := by
    calc
      _ ≤ ∑ p ∈ primeBin a z,2*((12*L*sieveV z/10^9)/(p:ℝ)) :=
        Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hpBound p hp) (by norm_num))
      _ = (12*L*sieveV z/10^9)*primeBinMass a z := by
        rw [primeBinMass,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := mul_le_of_le_one_right
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL₀) (sieveV_pos z).le) (by norm_num)) hmass
  change _ ≤ 13*L*sieveV z/10^9
  linarith only [hAnchor,hsum,mul_nonneg hL₀ (sieveV_pos z).le]

end
end TwinJacobsthal.Pass139
