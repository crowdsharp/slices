import TwinJacobsthal.Pass101VTail
import TwinJacobsthal.Pass103Constant
open Goldbach.ArithmeticSupports
namespace TwinJacobsthal.Pass103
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


private theorem exp_cut {z L : ℝ} (hL : 6000≤L) (hz : Real.exp L≤z) :
    1000000000 ≤ z ∧ L-1 ≤ Real.log (z-1) := by
  have he := Real.sum_le_exp_of_nonneg (x:=(6000:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hl := (Real.exp_le_exp.mpr hL).trans hz
  have hbig : (1000000000:ℝ)≤z := by linarith
  refine ⟨hbig,(Real.le_log_iff_exp_le (by linarith)).mpr ?_⟩
  have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h2 : 1 ≤ Real.exp (L-1) := Real.one_le_exp (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (L-1)).le
  rw [← Real.exp_add,sub_add_cancel] at h3
  linarith

/-- Lower bound under either cutoff retaining the 1/log(z-1) error.
Here L is a lower bound for log z. -/
theorem v_large_lower {z L : ℝ} (hL : 6000≤L) (hz : Real.exp L≤z) :
    let A : ℝ := (1-2/1000000000)*12*(6601533/10000000)*
      (2*157618371465308/1000000000000000)*(1-2*(104/125)/(L-1))
    A ≤ sieveVInclusive z*(Real.log z)^2 ∧ A ≤ sieveV z*(Real.log z)^2 := by
  obtain ⟨hz0,hlog⟩ := exp_cut hL hz
  let η : ℝ := (104/125)/(L-1)
  have e := (abs_le.mp (Pass101.reciprocal_error (z:=z) (by linarith))).2
  have hE := e.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith : 0<L-1) hlog)
  have hM := Pass100Replay.mertensProduct_log_lower_of_prime_error (by linarith : 1<z) hE
  have hV := (sieveV_log_sq_enclosure (by linarith : 3<z) (Real.exp_pos _).le hM le_rfl 0 (Nat.zero_le _)).1
  change 12*twinPrimeConstant*Real.exp (-Real.eulerMascheroniConstant-η)^2 ≤ _ at hV
  have hx : Real.exp (-Real.eulerMascheroniConstant-η)^2 =
      Real.exp (-2*Real.eulerMascheroniConstant)*Real.exp (-2*η) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [hx] at hV
  have he : 1-2*η ≤ Real.exp (-2*η) := by linarith [Real.add_one_le_exp (-2*η)]
  have hy : 2*157618371465308/1000000000000000 ≤ Real.exp (-2*Real.eulerMascheroniConstant) := by linarith only [initial_coefficient.1]
  have hη : η≤1/2 := (div_le_iff₀ (by linarith : 0<L-1)).mpr (by linarith)
  have hm := mul_le_mul hy he (by linarith : 0≤1-2*η) (Real.exp_pos _).le
  have hp := mul_le_mul (Pass99.twin_constant_lower) hm
    (mul_nonneg (by norm_num) (by linarith : 0≤1-2*η)) twinPrimeConstant_pos.le
  let B : ℝ := 12*(6601533/10000000)*(2*157618371465308/1000000000000000)*(1-2*η)
  have hB : B ≤ sieveV z*(Real.log z)^2 := by
    dsimp [B]; linarith only [hp,hV]
  have hB0 : 0≤B := by dsimp [B]; exact mul_nonneg (by norm_num) (by linarith)
  have hI := mul_le_mul_of_nonneg_right (sieveVInclusive_sharp_bounds (by linarith : 0<z)).1 (sq_nonneg (Real.log z))
  have hz' : 2/z ≤ 2/(1000000000:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz0
  have ha := mul_le_mul (sub_le_sub_left hz' 1) hB hB0 (by linarith : 0≤1-2/z)
  have hb := mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg (Real.log z))
  have heq : (1-2/1000000000)*12*(6601533/10000000)*(2*157618371465308/1000000000000000)*(1-2*(104/125)/(L-1)) =
      (1-2/1000000000)*B := by dsimp [B,η]; ring
  dsimp only
  rw [heq]
  constructor <;> linarith only [ha,hI,hb]

theorem v_large_6000 {z : ℝ} (hz : Real.exp 6000≤z) :
    2496562/1000000 ≤ sieveVInclusive z*(Real.log z)^2 ∧
    2496562/1000000 ≤ sieveV z*(Real.log z)^2 := by
  have h := v_large_lower (by norm_num : (6000:ℝ)≤6000) hz
  constructor <;> linarith only [h.1,h.2]

theorem anchor_v_input {z : ℝ} (hz : Real.exp 100000≤z) :
    let A : ℝ := 7803785304271943753637/3125000000000000000000
    A ≤ sieveVInclusive z*(Real.log z)^2 ∧ A ≤ sieveV z*(Real.log z)^2 := by
  have h := v_large_lower (by norm_num : (6000:ℝ)≤100000) hz
  constructor <;> linarith only [h.1,h.2]

end
end TwinJacobsthal.Pass103
