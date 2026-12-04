import TwinJacobsthal.Pass144BudgetBasics
import TwinJacobsthal.Pass144MediumTransfer

namespace TwinJacobsthal.Pass145
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass144
noncomputable section
set_option maxHeartbeats 5000000

private theorem log_block_cut {z : ℝ} (hz : 0 < z) {i b : ℕ} (hb : 0 < b) :
    Real.log (blockCut z i b) = (i:ℝ)*Real.log z/(b:ℝ) := by
  unfold blockCut meshCut
  rw [Real.log_rpow hz]
  push_cast
  have hb₀ : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [hb₀]
  ring

private theorem slope_decay_sq {z : ℝ} (hz : 1 < z) (hlog : 208000 ≤ Real.log z) :
    Real.exp (-(Real.log z/250)) ≤ (sieveV z)^2/10^40 := by
  let u := Real.log z/250
  have hu : (832:ℝ) ≤ u := by dsimp [u]; linarith
  have hu₀ : 0 < u := by linarith
  have hz₀ : 0 < z := by linarith
  have hz19 : (19:ℝ) ≤ z := by
    have hex : Real.exp 6000 ≤ z := (Real.le_log_iff_exp_le hz₀).mp (by linarith)
    linarith [Real.add_one_le_exp (6000:ℝ)]
  have hV₁ : 2 ≤ sieveV z*(Real.log z)^2 := by
    linarith only [(Pass100.lower_both_global hz19).1]
  have hV₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hV₁ 2
  have hV : 4 ≤ (sieveV z)^2*(Real.log z)^4 := by nlinarith only [hV₂]
  have hs := Real.pow_div_factorial_le_exp u hu₀.le 36
  have hpoly : (250:ℝ)^4*(Nat.factorial 36:ℕ) ≤ (4/10^40)*u^32 :=
    (by norm_num [Nat.factorial] : (250:ℝ)^4*(Nat.factorial 36:ℕ) ≤ (4/10^40)*832^32).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu 32) (by norm_num))
  have hx : (Real.log z)^4 ≤ (4/10^40)*Real.exp u := by
    have he : Real.log z=250*u := by unfold u; ring
    calc
      _ = (250*u)^4 := congrArg (fun v : ℝ => v^4) he
      _ ≤ ((4/10^40)*u^36)/(Nat.factorial 36:ℕ) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<(Nat.factorial 36:ℕ))).mpr
        calc
          _ = ((250:ℝ)^4*(Nat.factorial 36:ℕ))*u^4 := by ring
          _ ≤ ((4/10^40)*u^32)*u^4 := mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ = _ := by ring
      _ = (4/10^40)*(u^36/(Nat.factorial 36:ℕ)) := mul_div_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  have hdecay : (Real.log z)^4*Real.exp (-u) ≤ 4/10^40 := by
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos u)).mpr hx
  change Real.exp (-u) ≤ (sieveV z)^2/10^40
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Real.log z)^4)
  nlinarith only [hV,hdecay]

private theorem whole_sweep_mass {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 0 < i)
    (ha : i ≤ a) (hlarge : Real.exp 208000+1 ≤ blockCut z i a) :
    primeBinMass (blockCut z i a) z ≤ 2*Real.log ((a:ℝ)/i)+2/125000 := by
  let c := blockCut z i a
  have hcz : c ≤ z := blockCut_le_root hz.le hi ha
  have hc := abs_le.mp (stored_allowance_after hlarge)
  have hz' := abs_le.mp (stored_allowance_after (hlarge.trans hcz))
  have hi₀ : (0:ℝ) < i := by exact_mod_cast hi
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hl : Real.log (Real.log z)-Real.log (Real.log c) = Real.log ((a:ℝ)/i) := by
    rw [log_block_cut (by linarith : 0 < z) (show 0 < a by omega),
      Real.log_div (mul_ne_zero hi₀.ne' (Real.log_pos hz).ne') ha₀.ne',
      Real.log_mul hi₀.ne' (Real.log_pos hz).ne',Real.log_div ha₀.ne' hi₀.ne']
    ring
  rw [primeBinMass_eq_difference hcz]
  change 2*(primeReciprocalSum z-primeReciprocalSum c) ≤ _
  linarith only [hz'.2,hc.1,hl]

private theorem lower_density_log {z : ℝ} (hz : 1 < z) (hlog : 208000 ≤ Real.log z) :
    2 ≤ sieveV z*(Real.log z)^2 := by
  have he := (Real.le_log_iff_exp_le (by linarith : 0 < z)).mp (show 6000 ≤ Real.log z by linarith)
  have h19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  linarith only [(Pass100.lower_both_global h19).1]

private theorem one_le_half_scale {z : ℝ} (hz : 1 < z) (hlog : 208000 ≤ Real.log z)
    {i : ℕ} (hi : 32 ≤ i) : 1 ≤ scheduleScale z i/2 := by
  have hV := lower_density_log hz hlog
  have hl := Real.log_pos hz
  have hir : (32:ℝ) ≤ i := by exact_mod_cast hi
  have hpow : z ≤ z^((i:ℝ)/32) := by
    nth_rw 1 [←Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
  have he := Real.pow_div_factorial_le_exp (Real.log z) hl.le 11
  rw [Real.exp_log (by linarith : 0 < z)] at he
  norm_num [Nat.factorial] at he
  have hlog9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 208000) hlog 9
  unfold scheduleScale
  rw [div_div]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^40*2)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  have hprod := mul_le_mul_of_nonneg_right hlog9 (sq_nonneg (Real.log z))
  calc
    _ ≤ (Real.log z)^11/19958400 := by nlinarith only [hprod]
    _ ≤ 2*z := by linarith only [he]
    _ ≤ z*(sieveV z*(Real.log z)^2) := by
      rw [mul_comm 2 z]
      exact mul_le_mul_of_nonneg_left hV (by linarith)
    _ ≤ z^((i:ℝ)/32)*sieveV z*(Real.log z)^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (sieveV_pos _).le (sq_nonneg _))

private theorem level_at_cut {z : ℝ} (hz : 1 < z) {i a : ℕ} (ha : 0 < a) :
    (blockCut z i a)^((a:ℝ)/32)=z^((i:ℝ)/32) := by
  unfold blockCut meshCut
  rw [← Real.rpow_mul (by linarith : 0 ≤ z)]
  congr 1
  push_cast
  have h : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp [h]
  ring

theorem seed_norm_le {z : ℝ} (hz : 1 < z) (hlog : 208000 ≤ Real.log z)
    {i : ℕ} (hi : 32 ≤ i) :
    fullNorm z (strictSeed z (shortLevel z i)).upper.weights ≤ scheduleScale z i := by
  have hir : (32:ℝ) ≤ i := by exact_mod_cast hi
  have hl : 1 ≤ shortLevel z i := Real.one_le_rpow hz.le (by linarith)
  calc
    _ ≤ ((strictSeed z (shortLevel z i)).upper.budget:ℝ) :=
      Rat.cast_le.mpr (strictSeed z (shortLevel z i)).upper.remainder_le
    _ ≤ shortLevel z i/sieveV z := by
      simpa only [max_eq_right hl] using strictSeed_full_budget_le z (shortLevel z i)
    _ ≤ scheduleScale z i := by
      unfold shortLevel scheduleScale
      rw [sub_eq_add_neg,Real.rpow_add (by linarith : 0 < z), Real.rpow_def_of_pos
        (by linarith : 0 < z) (-(1/250):ℝ),mul_div_assoc,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_iff₀ (sieveV_pos _)).mpr
      convert slope_decay_sq hz hlog using 1
      · congr 1
        ring
      · ring

private theorem log_half_bound {r : ℝ} (hr : 0 < r) :
    Real.log r ≤ r/2-1+7/10 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < r/2 by positivity)
  rw [Real.log_div hr.ne' (by norm_num)] at h
  linarith only [h,Real.log_two_lt_d9]

private theorem block_density_medium {z p : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 0 < i) (ha : 0 < a)
    (hbig : Real.exp 208000+1 ≤ blockCut z i a)
    (hp : blockCut z i a ≤ p) (hpz : p ≤ z)
    {r C : ℝ} (hr : (a:ℝ)/i ≤ r) (hC : (1000020/1000000:ℝ)*r^2 ≤ C) :
    sieveV p ≤ C*sieveV z := by
  have hl := log_scale_above_mesh hz (show 0 < 32*i by omega) (show 0 < 32*a by omega) hp
  have hv := density_ratio_medium (hbig.trans hp) ((hbig.trans hp).trans hpz)
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hs := (div_le_iff₀ hi').mp hr
  push_cast at hl
  have hrat : Real.log z/Real.log p ≤ r := by
    apply (div_le_iff₀ hl.1).mpr
    have he := mul_le_mul_of_nonneg_right hs hl.1.le
    apply le_of_mul_le_mul_left _ hi'
    nlinarith only [hl.2,he]
  have hp₀ := div_nonneg (Real.log_pos hz).le hl.1.le
  apply (div_le_iff₀ (sieveV_pos _)).mp
  exact hv.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₀ hrat 2) (by norm_num)).trans hC)

theorem lower_slab_bounds {z : ℝ} (hz : 1 < z) {i : ℕ} (hi : 193 ≤ i) (ht : i ≤ 1008)
    (hbig : Real.exp 208000+1 ≤ blockCut z i 1008) :
    primeBinMass (blockCut z i 1008) z ≤ 5 ∧
      ∀ {p : ℝ}, blockCut z i 1008 ≤ p → p ≤ z → sieveV p ≤ 28*sieveV z := by
  have hi' : (193:ℝ) ≤ i := by exact_mod_cast hi
  have hr := block_ratio (a:=1008) (by norm_num) hi'
  refine ⟨?_,fun hp hpz => block_density_medium hz (by omega) (by decide) hbig hp hpz hr (by norm_num)⟩
  have hm := whole_sweep_mass hz (by omega : 0 < i) ht hbig
  have hlog := log_half_bound (div_pos (show (0:ℝ) < (1008:ℕ) by positivity)
    (show (0:ℝ) < i by linarith only [hi']))
  norm_num only [Nat.cast_ofNat] at hr hm hlog
  linarith only [hm,hr,hlog]

theorem upper_slab_bounds {z : ℝ} (hz : 1 < z) {i : ℕ} (hi : 225 ≤ i) (ht : i ≤ 688)
    (hbig : Real.exp 208000+1 ≤ blockCut z i 688) :
    primeBinMass (blockCut z i 688) z ≤ 3 ∧
      ∀ {p : ℝ}, blockCut z i 688 ≤ p → p ≤ z → sieveV p ≤ 10*sieveV z := by
  have hi' : (225:ℝ) ≤ i := by exact_mod_cast hi
  have hr := block_ratio (a:=688) (by norm_num) hi'
  refine ⟨?_,fun hp hpz => block_density_medium hz (by omega) (by decide) hbig hp hpz hr (by norm_num)⟩
  have hm := whole_sweep_mass hz (by omega : 0 < i) ht hbig
  have hlog := log_half_bound (div_pos (show (0:ℝ) < (688:ℕ) by positivity)
    (show (0:ℝ) < i by linarith only [hi']))
  norm_num only [Nat.cast_ofNat] at hr hm hlog
  linarith only [hm,hr,hlog]

theorem lower_anchor_norm {z : ℝ} (hz : 1 < z) {i : ℕ} (hi : 193 ≤ i) (ht : i ≤ 1008)
    (hbig : Real.exp 208000+1 ≤ blockCut z i 1008) (ha : 19 ≤ blockCut z i 1008) :
    fullNorm (blockCut z i 1008) (terminalLower (blockCut z i 1008) ha).weights ≤ scheduleScale z i := by
  let a := blockCut z i 1008
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have ha₀ : 0 < a := by linarith
  have hloga : 208000 ≤ Real.log a := by
    have he : Real.exp 208000 ≤ a := by linarith
    exact (Real.le_log_iff_exp_le ha₀).mpr he
  have hlogz : 208000 ≤ Real.log z := hloga.trans (Real.log_le_log ha₀ haz)
  have haV := (lower_slab_bounds hz hi ht hbig).2 le_rfl haz
  have hel := Pass114.million_log_four_le_hundredth
    ((Real.le_log_iff_exp_le ha₀).mp (show 6000 ≤ Real.log a by linarith))
  have hsep : ((56*10^34):ℝ) ≤ a^(49/100:ℝ) := by
    rw [Real.rpow_def_of_pos ha₀]
    have hl : (101920:ℝ) ≤ Real.log a*(49/100) := by linarith only [hloga]
    have he := Real.pow_div_factorial_le_exp (Real.log a*(49/100))
      (show 0 ≤ Real.log a*(49/100) by linarith) 10
    norm_num [Nat.factorial] at he
    exact (by norm_num : ((56*10^34):ℝ) ≤ 101920^10/3628800).trans
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 10) (by norm_num)).trans he)
  have hlogpart : (56*10^40:ℝ)*(Real.log a)^4 ≤ a^(1/2:ℝ) := calc
    _ = (56*10^34)*(1000000*(Real.log a)^4) := by ring
    _ ≤ a^(49/100:ℝ)*a^(1/100:ℝ) := mul_le_mul hsep hel (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add ha₀]; norm_num
  have he := Pass114.normalized_envelope ha (show (0:ℝ) ≤ 15 by norm_num)
  rw [show (2*15+1:ℝ)=31 by norm_num] at he
  have hroot := (div_le_iff₀ (sieveV_pos _)).mp he
  have hscale := level_at_cut hz (i:=i) (show 0 < 1008 by decide)
  change a^((1008:ℝ)/32)=_ at hscale
  have hpow : a^(31:ℝ)*a^(1/2:ℝ)=z^((i:ℝ)/32) := by
    rw [← Real.rpow_add ha₀,← hscale]; norm_num
  have hrem := terminal_lower_root_remainder ha
  have hsmall : Pass112.remainderEnvelope a 15 ≤ scheduleScale z i/2 := by
    unfold scheduleScale
    rw [div_div,← hpow]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^40*2)).mpr
    calc
      _ ≤ a^(31:ℝ)*(Real.log a)^4*sieveV a*(10^40*2) :=
        mul_le_mul_of_nonneg_right hroot (by norm_num)
      _ ≤ a^(31:ℝ)*(Real.log a)^4*(28*sieveV z)*(10^40*2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haV (by positivity)) (by norm_num)
      _ = (a^(31:ℝ)*sieveV z)*((56*10^40)*(Real.log a)^4) := by ring
      _ ≤ (a^(31:ℝ)*sieveV z)*a^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hlogpart
          (mul_nonneg (Real.rpow_nonneg ha₀.le _) (sieveV_pos z).le)
      _ = _ := by ring
  have hemp : |(terminalLower a ha).weights ∅| ≤ 1 := by
    rcases (terminalLower a ha).certificate.root_coefficient with h|h <;> simp [h]
  have hc : ((|(terminalLower a ha).weights ∅|:ℚ):ℝ) ≤ 1 := by exact_mod_cast hemp
  have h1 := one_le_half_scale hz hlogz (show 32 ≤ i by omega)
  unfold fullNorm
  rw [sieveRemainder_eq_nontrivial]
  push_cast only [Rat.cast_add]
  linarith only [hrem,hc,h1,hsmall]

theorem upper_anchor_norm {z : ℝ} (hz : 1 < z) {i : ℕ} (hi : 225 ≤ i) (ht : i ≤ 688)
    (hbig : Real.exp 208000+1 ≤ blockCut z i 688) :
    fullNorm (blockCut z i 688) (upperSweepAnchor z i) ≤ 10*scheduleScale z i := by
  let a := blockCut z i 688
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have ha : 1 < a := by linarith [Real.add_one_le_exp (208000:ℝ)]
  have hlog : 208000 ≤ Real.log a := (Real.le_log_iff_exp_le (by linarith : 0 < a)).mpr
    (by linarith : Real.exp 208000 ≤ a)
  have h := seed_norm_le ha hlog (show 32 ≤ 688 by decide)
  have hv := (upper_slab_bounds hz hi ht hbig).2 le_rfl haz
  change fullNorm a (upperSweepAnchor z i) ≤ _
  apply h.trans
  unfold scheduleScale
  rw [level_at_cut hz (show 0 < 688 by decide)]
  have hprod := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg (by linarith : 0 ≤ z) ((i:ℝ)/32))
  linarith only [hprod]

end
end TwinJacobsthal.Pass145
