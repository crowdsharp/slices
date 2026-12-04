import TwinJacobsthal.Pass139BlockData
import TwinJacobsthal.Pass128MeshChain

namespace TwinJacobsthal.Pass139
open Pass126 Pass127 Pass128
noncomputable section
set_option maxHeartbeats 3800000

def blockCut (z : ℝ) (i b : ℕ) : ℝ := meshCut z (32*i) (32*b)

theorem blockCut_le_root {z : ℝ} (hz : 1 ≤ z) {i a : ℕ} (hi : 0 < i) (ha : i ≤ a) :
    blockCut z i a ≤ z :=
  meshCut_le_parent hz (by omega) (by omega)

theorem blockCut_high {z : ℝ} (hz : 1 < z) {i a : ℕ} (ha : 0 < a)
    (hheight : 600001*(a:ℝ) ≤ (i:ℝ)*Real.log z) :
    Real.exp 600000+1 ≤ blockCut z i a := by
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
  have he : Real.exp 600001 ≤ blockCut z i a := (Real.le_log_iff_exp_le (meshCut_pos hz₀ _ _)).mp hc
  have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
  rw [← Real.exp_add] at hs
  have hh := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 600000)
  norm_num at hs ⊢
  linarith only [he,hs,hh]

private theorem local_density_coefficient {z p : ℝ} (hz : 1 < z)
    (hzlarge : Real.exp 600000+1 ≤ z) (hplarge : Real.exp 600000+1 ≤ p)
    {i b : ℕ} (hi : 0 < i) (hb : 0 < b) (hp : blockCut z i b ≤ p) :
    ((32*i:ℕ):ℝ)^2*(sieveV p/sieveV z) ≤ (125001/125000:ℝ)*((32*b:ℕ):ℝ)^2 := by
  have hl := log_scale_above_mesh hz (show 0 < 32*i by omega) (show 0 < 32*b by omega) hp
  have hr := density_ratio_large hplarge hzlarge
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hz).le) hl.2 2
  have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg ((32*i:ℕ):ℝ))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl.1)
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log p))
  have he : (((32*i:ℕ):ℝ)^2*((125001/125000)*(Real.log z/Real.log p)^2))*(Real.log p)^2 =
      (125001/125000)*(((32*i:ℕ):ℝ)*Real.log z)^2 := by
    field_simp [hl.1.ne']
    <;> ring
  rw [he] at h
  have hb' := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 125001/125000)
  nlinarith only [h,hb']

private theorem block_bin_mass {z : ℝ} (hz : 1 < z) {i b : ℕ} (hi : 0 < i) (hb : 0 < b)
    (hlarge : Real.exp 600000+1 ≤ blockCut z i (b+1)) :
    primeBinMass (blockCut z i (b+1)) (blockCut z i b) ≤ 2/(b:ℝ)+2/125000 := by
  let a := blockCut z i (b+1)
  let c := blockCut z i b
  have hac : a ≤ c := meshCut_antitone hz.le _ (by omega) (by omega)
  have hex := Real.exp_le_exp.mpr (by norm_num : (208000:ℝ) ≤ 600000)
  have ha := abs_le.mp (stored_allowance_after (by linarith only [hex,hlarge] : Real.exp 208000+1 ≤ a))
  have hc := abs_le.mp (stored_allowance_after (by linarith only [hex,hlarge,hac] : Real.exp 208000+1 ≤ c))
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
    (125001/125000:ℝ)*((32*(b+1):ℕ):ℝ)^2*(2/(b:ℝ)+2/125000) ≤ blockMass b := by
  have hh := le_roundUp_mul (125001*(32*(b+1))^2*(250000+2*b))
    (b:=125000^2*b) (by positivity)
  change 125001*(32*(b+1))^2*(250000+2*b) ≤ blockMass b*(125000^2*b) at hh
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hh'
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 125000^2*(b:ℝ) by positivity)
  have he : (125001/125000:ℝ)*((32*(b+1):ℕ):ℝ)^2*(2/(b:ℝ)+2/125000)*(125000^2*(b:ℝ)) =
      125001*(32*((b:ℝ)+1))^2*(250000+2*(b:ℝ)) := by
    push_cast
    field_simp
    <;> ring
  rw [he]
  norm_num at hh' ⊢
  exact hh'

private theorem anchor_mass_cast (a e : ℕ) :
    (125001/125000:ℝ)*((32*a:ℕ):ℝ)^2*(e:ℝ) ≤ anchorMass a e := by
  have hh := le_roundUp_mul (125001*(32*a)^2*e) (b:=125000) (by decide)
  change 125001*(32*a)^2*e ≤ anchorMass a e*125000 at hh
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hh' ⊢
  nlinarith only [hh']

private theorem density_block_le {z : ℝ} (hz : 1 < z)
    (hzlarge : Real.exp 600000+1 ≤ z) {i b : ℕ} (hi : 0 < i) (hb : 0 < b)
    (hlarge : Real.exp 600000+1 ≤ blockCut z i (b+1)) :
    ((32*i:ℕ):ℝ)^2*(∑ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
        (2/(p:ℝ))*(sieveV p/sieveV z)) ≤ blockMass b := by
  calc
    _ ≤ (125001/125000:ℝ)*((32*(b+1):ℕ):ℝ)^2*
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
theorem block_chain_cost {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 0 < i) (ha : i ≤ a)
    (hlarge : Real.exp 600000+1 ≤ blockCut z i a)
    (E : ℝ) (e : ℕ) (err : ℕ → ℕ) (F : ℕ → ℝ) (he : E ≤ e)
    (hf : ∀ k < a-i, ∀ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)), F p ≤ err (i+k)) :
    ((32*i:ℕ):ℝ)^2*((sieveV (blockCut z i a)/sieveV z)*E+
      ∑ p ∈ primeBin (blockCut z i a) z, ((2/(p:ℝ))*(sieveV p/sieveV z))*F p) ≤
      (anchorMass a e:ℝ)+∑ k ∈ Finset.range (a-i),(blockMass (i+k):ℝ)*(err (i+k):ℝ) := by
  have hzlarge := hlarge.trans (blockCut_le_root hz.le hi ha)
  have he₀ := local_density_coefficient hz hzlarge hlarge hi (show 0 < a by omega)
    (le_refl (blockCut z i a))
  have he₁ : ((32*i:ℕ):ℝ)^2*((sieveV (blockCut z i a)/sieveV z)*E) ≤ anchorMass a e := by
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
  have hbig : Real.exp 600000+1 ≤ blockCut z i (i+k+1) :=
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
end TwinJacobsthal.Pass139
