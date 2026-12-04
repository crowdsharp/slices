import TwinJacobsthal.Pass100VBoth
import TwinJacobsthal.Pass99Constant
import TwinJacobsthal.Pass95TailArithmetic
import TwinJacobsthal.Pass96VRange200000
import TwinJacobsthal.Pass96VBoth
open Goldbach.ArithmeticSupports
namespace TwinJacobsthal.Pass100
noncomputable section
private theorem sieveVFactorNat_ge_one_sub_two_div {z : ℝ} (hz : 0<z)
    {n : ℕ} (hn : z≤n) : 1-2/z≤sieveVFactorNat n := by
  unfold sieveVFactorNat
  split_ifs
  · have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hz hn
    linarith
  · have : 0≤(2:ℝ)/z := by positivity
    linarith

/-- A cutoff-dependent replacement for the earlier uniform factor 3/5. -/
private theorem sieveVInclusive_sharp_bounds {z : ℝ} (hz : 0<z) :
    (1-2/z)*sieveV z≤sieveVInclusive z ∧ sieveVInclusive z≤sieveV z := by
  refine ⟨?_, (sieveVInclusive_bounds z).2⟩
  have hN : ⌊z⌋₊+1≤⌈z⌉₊+1 := Nat.add_le_add_right (Nat.floor_le_ceil z) 1
  calc
    (1-2/z)*sieveV z≤sieveV z*sieveVFactorNat ⌈z⌉₊ := by
      nlinarith [mul_le_mul_of_nonneg_right
        (sieveVFactorNat_ge_one_sub_two_div hz (Nat.le_ceil z)) (sieveV_pos z).le]
    _ = sieveVPartialProduct (⌈z⌉₊+1) := by
      rw [sieveVPartialProduct, Finset.prod_range_succ]
      rfl
    _ ≤ sieveVInclusive z := sieveVPartialProduct_antitone hN


private theorem scaled (L : ℝ) : (83/50)/(83/61*L)=(61/50)/L := by
  by_cases h : L=0
  · simp [h]
  · field_simp
    <;> ring

theorem lower_after {z : ℝ} (hz : 200000≤z)
    (hM : Real.exp (-Real.eulerMascheroniConstant-(61/50)/Real.log (z-1)) ≤ mertensProduct z*Real.log z) :
    2030791/1000000 ≤ sieveVInclusive z*(Real.log z)^2 ∧ 2030791/1000000 ≤ sieveV z*(Real.log z)^2 := by
  have hL := band_log_ge_twelve_of_180k (by linarith : (180000:ℝ) ≤ z-1)
  have hd : 2/z ≤ (1/100000:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have ha := Pass95.lower_tail_arithmetic (L:=83/61*Real.log (z-1)) (by linarith)
    eulerMascheroniConstant_enclosure_pass34.2 twinPrimeConstant_enclosure.1 hd
  rw [scaled] at ha
  have hV := (sieveV_log_sq_enclosure (by linarith : 3<z) (Real.exp_pos _).le hM le_rfl 0 (Nat.zero_le _)).1
  have hs := sieveVInclusive_sharp_bounds (by linarith : 0<z)
  have hi := mul_le_mul_of_nonneg_right hs.1 (sq_nonneg (Real.log z))
  have hh := mul_le_mul_of_nonneg_left hV (show 0 ≤ 1-2/z by linarith)
  have hh' := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg (Real.log z))
  constructor <;> nlinarith only [ha,hh,hi,hh']

theorem upper_after {z : ℝ} (hz : Real.exp 287+1≤z)
    (hM : mertensProduct z*Real.log z ≤ Real.exp (-Real.eulerMascheroniConstant+
      (61/50)/Real.log (z-1)+1/(z-1))) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧ sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have hL : 287≤Real.log (z-1) := by
    simpa using Real.log_le_log (Real.exp_pos _) (show Real.exp 287 ≤ z-1 by linarith)
  have he := Real.sum_le_exp_of_nonneg (x:=(287:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hz0 : 1000000 ≤ z-1 := by linarith
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000) hz0
  have ha := Pass95.upper_tail_arithmetic (L:=83/61*Real.log (z-1)) (by linarith)
    eulerMascheroniConstant_enclosure_pass34.1 (le_refl (66016325/100000000:ℝ)) hd
  rw [scaled] at ha
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    have : (40000:ℝ)≤⌈z⌉₊ := (show (40000:ℝ)≤z by linarith).trans (Nat.le_ceil z)
    exact_mod_cast this)).2
  have hv := sieveV_normalized_eq_twin_partial (by linarith : 3<z)
  have heq := (div_eq_iff (show 12*(mertensProduct z)^2≠0 by
    have := mertensPartialProduct_pos ⌈z⌉₊; change 12*(mertensPartialProduct ⌈z⌉₊)^2≠0; positivity)).mp hv
  have hpos : 0 ≤ mertensProduct z*Real.log z := mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith))
  have hsq := pow_le_pow_left₀ hpos hM 2
  have hh := mul_le_mul (hr.trans (show (66016325/100000000:ℝ) ≤ 66016325/100000000+1/(z-1) by
    have : 0 ≤ 1/(z-1) := by positivity
    linarith)) hsq (sq_nonneg _) (by positivity)
  have H : sieveV z*(Real.log z)^2 ≤ 2518824/1000000 := by rw [heq]; nlinarith only [hh,ha]
  exact ⟨H,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans H⟩
end
end TwinJacobsthal.Pass100
