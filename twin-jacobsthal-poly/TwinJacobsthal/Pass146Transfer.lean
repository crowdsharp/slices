import TwinJacobsthal.Pass139BlockTransfer

namespace TwinJacobsthal.Pass146
open Pass126 Pass127 Pass128 Pass139
noncomputable section
set_option maxHeartbeats 4000000

private theorem sweep_cutoff_size {x : ℝ} (hx : Real.exp 30000 + 1 ≤ x) :
    1000000001 ≤ x := by
  have he := Real.sum_le_exp_of_nonneg (x := (30000 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith

private theorem sweep_cutoff_error {x : ℝ} (hx : Real.exp 30000 + 1 ≤ x) :
    |Pass100Replay.primeReciprocalError x| ≤ (104 / 125 : ℝ) / 30000 := by
  have h := Pass126.reciprocal_error_after (by norm_num : (100 : ℝ) ≤ 30000) hx
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private theorem mertens_square_ratio_sweep {x y : ℝ}
    (hx : Real.exp 30000 + 1 ≤ x) (hy : Real.exp 30000 + 1 ≤ y) :
    (mertensProduct x * Real.log x)^2 ≤
      (1000000 / 999889 : ℝ) * (mertensProduct y * Real.log y)^2 := by
  have hxn := sweep_cutoff_size hx
  have hyn := sweep_cutoff_size hy
  have hr := mertens_normalized_ratio (by linarith : 1 < x) (by linarith : 1 < y)
    (sweep_cutoff_error hx) (sweep_cutoff_error hy)
  have hx0 := (Pass100Replay.mertensProduct_log_pos (by linarith : 1 < x)).le
  have hy0 := (Pass100Replay.mertensProduct_log_pos (by linarith : 1 < y)).le
  have hs := pow_le_pow_left₀ hx0 hr 2
  rw [mul_pow (Real.exp _) _, sq (Real.exp _), ← Real.exp_add] at hs
  have hsmall := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000000)
    (show (1000000000 : ℝ) ≤ x - 1 by linarith)
  have harg : (2 * ((104 / 125 : ℝ) / 30000) + 1 / (x - 1)) +
      (2 * ((104 / 125 : ℝ) / 30000) + 1 / (x - 1)) ≤ 111 / 1000000 := by
    linarith only [hsmall]
  have he := (Real.exp_le_exp.mpr harg).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have hq : Real.exp ((2 * ((104 / 125 : ℝ) / 30000) + 1 / (x - 1)) +
      (2 * ((104 / 125 : ℝ) / 30000) + 1 / (x - 1))) ≤ 1000000 / 999889 := by
    norm_num at he ⊢
    exact he
  exact hs.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

theorem normalized_density_ratio_sweep {x y : ℝ}
    (hx : Real.exp 30000 + 1 ≤ x) (hy : Real.exp 30000 + 1 ≤ y) :
    sieveV x * (Real.log x)^2 ≤
      (1000115 / 1000000 : ℝ) * (sieveV y * (Real.log y)^2) := by
  have hxn := sweep_cutoff_size hx
  have hyn := sweep_cutoff_size hy
  have ht := twin_partial_ratio (by linarith : 200000 ≤ x) (by linarith : 3 < y)
  have hm := mertens_square_ratio_sweep hx hy
  have hb := mul_le_mul ht hm (sq_nonneg _) (by
    have := twinPrimePartialProduct_pos ⌈y⌉₊
    positivity : 0 ≤ (800000 / 799999 : ℝ) * twinPrimePartialProduct ⌈y⌉₊)
  have hc := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 12)
  have hxV : sieveV x * (Real.log x)^2 =
      12 * (twinPrimePartialProduct ⌈x⌉₊ * (mertensProduct x * Real.log x)^2) := by
    rw [sieveV_factorization (by linarith : 3 < x)]
    ring
  have hyV : 12 * (((800000 / 799999 : ℝ) * twinPrimePartialProduct ⌈y⌉₊) *
      ((1000000 / 999889 : ℝ) * (mertensProduct y * Real.log y)^2)) =
      ((800000 / 799999 : ℝ) * (1000000 / 999889)) * (sieveV y * (Real.log y)^2) := by
    rw [sieveV_factorization (by linarith : 3 < y)]
    ring
  rw [← hxV, hyV] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (sieveV_pos y).le (sq_nonneg _)))

theorem density_ratio_sweep {x y : ℝ}
    (hx : Real.exp 30000 + 1 ≤ x) (hy : Real.exp 30000 + 1 ≤ y) :
    sieveV x / sieveV y ≤ (1000115 / 1000000 : ℝ) * (Real.log y / Real.log x)^2 := by
  have hn := sweep_cutoff_size hx
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  apply (div_le_iff₀ (sieveV_pos y)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  have h := normalized_density_ratio_sweep hx hy
  convert h using 1
  field_simp
  <;> ring


/-- Rounded prime-chain costs with the reciprocal allowance at exp(30000)+1. -/
def sweepBlockMass (b : ℕ) : ℕ :=
  roundUp (1000115*(32*(b+1))^2*(7500000+416*b)) (1000000*3750000*b)

def sweepAnchorMass (a e : ℕ) : ℕ :=
  roundUp (1000115*(32*a)^2*e) 1000000

theorem blockCut_sweep {z : ℝ} (hz : 1 < z) {i a : ℕ} (ha : 0 < a)
    (hheight : 30001*(a:ℝ) ≤ (i:ℝ)*Real.log z) :
    Real.exp 30000+1 ≤ blockCut z i a := by
  have hz₀ : 0 < z := by linarith
  have ha₀ : (0:ℝ) < a := by exact_mod_cast ha
  have hl : Real.log (blockCut z i a) = (i:ℝ)*Real.log z/(a:ℝ) := by
    unfold blockCut meshCut
    rw [Real.log_rpow hz₀]
    push_cast
    field_simp [ha₀.ne']
    ring
  have hc := (le_div_iff₀ ha₀).mpr hheight
  rw [← hl] at hc
  have he : Real.exp 30001 ≤ blockCut z i a := (Real.le_log_iff_exp_le (meshCut_pos hz₀ _ _)).mp hc
  have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 30000).le
  rw [← Real.exp_add] at hs
  have hh := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 30000)
  norm_num at hs ⊢
  linarith only [he,hs,hh]

private theorem local_density_coefficient {z p : ℝ} (hz : 1 < z)
    (hzlarge : Real.exp 30000+1 ≤ z) (hplarge : Real.exp 30000+1 ≤ p)
    {i b : ℕ} (hi : 0 < i) (hb : 0 < b) (hp : blockCut z i b ≤ p) :
    ((32*i:ℕ):ℝ)^2*(sieveV p/sieveV z) ≤ (1000115/1000000:ℝ)*((32*b:ℕ):ℝ)^2 := by
  have hl := log_scale_above_mesh hz (show 0 < 32*i by omega) (show 0 < 32*b by omega) hp
  have hr := density_ratio_sweep hplarge hzlarge
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hz).le) hl.2 2
  have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg ((32*i:ℕ):ℝ))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl.1)
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log p))
  have he : (((32*i:ℕ):ℝ)^2*((1000115/1000000)*(Real.log z/Real.log p)^2))*(Real.log p)^2 =
      (1000115/1000000)*(((32*i:ℕ):ℝ)*Real.log z)^2 := by
    field_simp [hl.1.ne']
    <;> ring
  rw [he] at h
  have hb' := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 1000115/1000000)
  nlinarith only [h,hb']

/-- The centered reciprocal-prime error at the cutoff used by the sweeps. -/
theorem reciprocal_allowance {z : ℝ} (hz : Real.exp 30000+1 ≤ z) :
    |2*primeReciprocalSum z-2*Real.log (Real.log z)-
      2*Pass100Replay.primeReciprocalSeriesConstant| ≤ 208/3750000 := by
  have h := reciprocal_error_after (by norm_num : (100:ℝ) ≤ 30000) hz
  unfold Pass100Replay.primeReciprocalError at h
  convert h using 1 <;> ring

private theorem block_bin_mass {z : ℝ} (hz : 1 < z) {i b : ℕ} (hi : 0 < i) (hb : 0 < b)
    (hlarge : Real.exp 30000+1 ≤ blockCut z i (b+1)) :
    primeBinMass (blockCut z i (b+1)) (blockCut z i b) ≤ 2/(b:ℝ)+416/3750000 := by
  let a := blockCut z i (b+1)
  let c := blockCut z i b
  have hac : a ≤ c := meshCut_antitone hz.le _ (by omega) (by omega)
  have ha := abs_le.mp (reciprocal_allowance hlarge)
  have hc := abs_le.mp (reciprocal_allowance (hlarge.trans hac))
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  have hratio : Real.log (Real.log c)-Real.log (Real.log a) ≤ 1/(b:ℝ) := by
    unfold c a blockCut
    rw [meshCut_loglog hz (by omega : 0 < 32*i) (by omega : 0 < 32*b),
      meshCut_loglog hz (by omega : 0 < 32*i) (by omega : 0 < 32*(b+1))]
    push_cast
    have he : ((32:ℝ)*(b+1))/(32*b)=1+1/b := by field_simp; ring
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ)<(32*(b+1))/(32*b) by positivity)
    rw [Real.log_div (by positivity) (by positivity),he] at hl
    linarith only [hl]
  rw [primeBinMass_eq_difference hac]
  change 2*(primeReciprocalSum c-primeReciprocalSum a) ≤ _
  rw [← mul_one_div (2:ℝ)]
  linarith only [ha.1,hc.2,hratio]

private theorem block_mass_cast {b : ℕ} (hb : 0 < b) :
    (1000115/1000000:ℝ)*((32*(b+1):ℕ):ℝ)^2*(2/(b:ℝ)+416/3750000) ≤ sweepBlockMass b := by
  have hh := le_roundUp_mul (1000115*(32*(b+1))^2*(7500000+416*b))
    (b:=1000000*3750000*b) (by positivity)
  change 1000115*(32*(b+1))^2*(7500000+416*b) ≤ sweepBlockMass b*(1000000*3750000*b) at hh
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hh'
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1000000*3750000*(b:ℝ) by positivity)
  have he : (1000115/1000000:ℝ)*((32*(b+1):ℕ):ℝ)^2*(2/(b:ℝ)+416/3750000)*(1000000*3750000*(b:ℝ)) =
      1000115*(32*((b:ℝ)+1))^2*(7500000+416*(b:ℝ)) := by
    push_cast
    field_simp
    <;> ring
  rw [he]
  norm_num at hh' ⊢
  exact hh'

private theorem anchor_mass_cast (a e : ℕ) :
    (1000115/1000000:ℝ)*((32*a:ℕ):ℝ)^2*(e:ℝ) ≤ sweepAnchorMass a e := by
  have hh := le_roundUp_mul (1000115*(32*a)^2*e) (b:=1000000) (by decide)
  change 1000115*(32*a)^2*e ≤ sweepAnchorMass a e*1000000 at hh
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hh' ⊢
  nlinarith only [hh']

private theorem density_block_le {z : ℝ} (hz : 1 < z)
    (hzlarge : Real.exp 30000+1 ≤ z) {i b : ℕ} (hi : 0 < i) (hb : 0 < b)
    (hlarge : Real.exp 30000+1 ≤ blockCut z i (b+1)) :
    ((32*i:ℕ):ℝ)^2*(∑ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
        (2/(p:ℝ))*(sieveV p/sieveV z)) ≤ sweepBlockMass b := by
  calc
    _ ≤ (1000115/1000000:ℝ)*((32*(b+1):ℕ):ℝ)^2*
        primeBinMass (blockCut z i (b+1)) (blockCut z i b) := by
      rw [primeBinMass,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hlo := (mem_primeBin.mp hp).2.1
      have hd := local_density_coefficient hz hzlarge (hlarge.trans hlo) hi (by omega) hlo
      convert mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ 2/(p:ℝ) by positivity) using 1 <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (block_bin_mass hz hi hb hlarge) (by positivity)).trans
      (block_mass_cast hb)

/-- Transfer rounded bounds for a chain of coarse half-open prime bins. -/
theorem sweep_block_chain_cost {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 0 < i) (ha : i ≤ a)
    (hlarge : Real.exp 30000+1 ≤ blockCut z i a)
    (E : ℝ) (e : ℕ) (err : ℕ → ℕ) (F : ℕ → ℝ) (he : E ≤ e)
    (hf : ∀ k < a-i, ∀ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)), F p ≤ err (i+k)) :
    ((32*i:ℕ):ℝ)^2*((sieveV (blockCut z i a)/sieveV z)*E+
      ∑ p ∈ primeBin (blockCut z i a) z, ((2/(p:ℝ))*(sieveV p/sieveV z))*F p) ≤
      (sweepAnchorMass a e:ℝ)+∑ k ∈ Finset.range (a-i),(sweepBlockMass (i+k):ℝ)*(err (i+k):ℝ) := by
  have hzlarge := hlarge.trans (blockCut_le_root hz.le hi ha)
  have he₀ := local_density_coefficient hz hzlarge hlarge hi (show 0 < a by omega)
    (le_refl (blockCut z i a))
  have he₁ : ((32*i:ℕ):ℝ)^2*((sieveV (blockCut z i a)/sieveV z)*E) ≤ sweepAnchorMass a e := by
    calc
      _ ≤ ((32*i:ℕ):ℝ)^2*((sieveV (blockCut z i a)/sieveV z)*(e:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
          (div_nonneg (sieveV_pos _).le (sieveV_pos _).le)) (sq_nonneg _)
      _ = (((32*i:ℕ):ℝ)^2*(sieveV (blockCut z i a)/sieveV z))*(e:ℝ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right he₀ (Nat.cast_nonneg _)).trans (anchor_mass_cast a e)
  have hpart := prime_bin_sum_partition (fun b => blockCut z i (i+b)) (a-i)
    (by intro k _; exact meshCut_antitone hz.le _ (by omega) (by omega))
    (fun p => ((2/(p:ℝ))*(sieveV p/sieveV z))*F p)
  have hself : blockCut z i i=z := by
    unfold blockCut meshCut
    rw [div_self (by exact_mod_cast (show 32*i ≠ 0 by omega)),Real.rpow_one]
  simp only [Nat.add_sub_of_le ha,Nat.add_zero,hself,Nat.add_assoc] at hpart
  rw [hpart,mul_add,Finset.mul_sum]
  apply add_le_add he₁
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hbig : Real.exp 30000+1 ≤ blockCut z i (i+k+1) :=
    hlarge.trans (meshCut_antitone hz.le _ (by omega) (by omega))
  have hmass := density_block_le hz hzlarge hi (b:=i+k) (by omega) hbig
  calc
    _ ≤ ((32*i:ℕ):ℝ)^2*
        (∑ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)),
          ((2/(p:ℝ))*(sieveV p/sieveV z))*(err (i+k):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hf k hk' p hp)
        (mul_nonneg (by positivity) (div_nonneg (sieveV_pos _).le (sieveV_pos _).le))
    _ = (((32*i:ℕ):ℝ)^2*(∑ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)),
        (2/(p:ℝ))*(sieveV p/sieveV z)))*(err (i+k):ℝ) := by rw [←Finset.sum_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)

end
end TwinJacobsthal.Pass146
