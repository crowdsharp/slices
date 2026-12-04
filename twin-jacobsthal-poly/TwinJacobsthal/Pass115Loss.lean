import TwinJacobsthal.Pass111Level
import TwinJacobsthal.Pass115Kernel
import TwinJacobsthal.Pass110RealCutoff
import TwinJacobsthal.Pass110Product

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107 Pass110 Pass111 Pass112
noncomputable section

private theorem seeded_loss_factor {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 8 < cubicDenominator k) {p : ℕ}
    (hp : p ∈ roughPrimes ⌈z⌉₊) :
    (sieveV p/sieveV z)*(1/normalizedJ (roughPrimes p) (z^k)-1) ≤
      (3/2)*((64/9)/(cubicDenominator k-64/9))*(Real.log p/Real.log z) := by
  have h := mem_roughPrimes.mp hp
  have hpr : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpz : (p:ℝ) < z := Nat.lt_ceil.mp h.1
  have lp := Real.log_pos hpr
  have lz := Real.log_pos (show 1 < z by linarith)
  let a := Real.log z/Real.log p
  have ha : 1 ≤ a := (one_le_div lp).mpr (Real.log_le_log (by linarith) hpz.le)
  have hv := (Pass100.lower_both_global hz).1
  have hu := prime_product_upper h.2.2 h.2.1
  have scale : a*Real.log p=Real.log z := div_mul_cancel₀ _ lp.ne'
  have hratio : sieveV p/sieveV z ≤ (3/2)*a^2 := by
    apply (div_le_iff₀ (sieveV_pos _)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos lp)
    have hscale : (3/2)*a^2*sieveV z*(Real.log p)^2 =
        (3/2)*(sieveV z*(Real.log z)^2) := by
      rw [←scale]
      ring
    rw [hscale]
    linarith only [hu,hv]
  have J := seeded_cubic_inverse hpr hk ha hd
  unfold arithmetic at J
  rw [level_real hpr (by linarith : 0 < z)] at J
  let e := 1/normalizedJ (roughPrimes p) (z^k)-1
  change a^3*e ≤ (64/9)/(cubicDenominator k-64/9) at J
  have hpP (r : ℕ) (hr : r ∈ roughPrimes p) : 3 ≤ r := by
    have := (mem_roughPrimes.mp hr).2.1
    omega
  have jle := (normalizedJ_bounds hpP (z^k)).2
  have jpos := normalizedJ_at_pos hz (by linarith) hd hp
  have ep : 0 ≤ e := sub_nonneg.mpr ((le_div_iff₀ jpos).mpr (by linarith))
  have b := mul_le_mul_of_nonneg_right hratio ep
  have inv : (Real.log p/Real.log z)*a = 1 := by
    dsimp [a]
    field_simp [lp.ne',lz.ne']
  change (sieveV p/sieveV z)*e ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < a by linarith)
  have B := mul_le_mul_of_nonneg_right b (show 0 ≤ a by linarith)
  have he : (3/2)*((64/9)/(cubicDenominator k-64/9))*(Real.log p/Real.log z)*a =
      (3/2)*((64/9)/(cubicDenominator k-64/9)) := by rw [mul_assoc,inv,mul_one]
  rw [he]
  linarith only [B,J]

/-- A reusable all-prime loss bound for real cutoff exponents. -/
theorem seeded_loss {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 8 < cubicDenominator k) :
    lossAt z (z^k) ≤ (153/50)*((64/9)/(cubicDenominator k-64/9)) := by
  have hC : 0 ≤ (64/9)/(cubicDenominator k-64/9) := div_nonneg (by norm_num) (by linarith)
  have b := Finset.sum_le_sum (s:=roughPrimes ⌈z⌉₊) (fun p hp =>
    mul_le_mul_of_nonneg_left (seeded_loss_factor hz hk hd hp) (by positivity : 0 ≤ 2/(p:ℝ)))
  simp only [←mul_assoc] at b
  have he (p : ℕ) : 2/(p:ℝ)*(3/2)*((64/9)/(cubicDenominator k-64/9))*(Real.log p/Real.log z) =
      ((3/2)*((64/9)/(cubicDenominator k-64/9)))*(2/(p:ℝ)*(Real.log p/Real.log z)) := by ring
  simp_rw [he] at b
  rw [←Finset.mul_sum] at b
  have ht := mul_le_mul_of_nonneg_left (mass_real hz) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) hC)
  unfold lossAt
  linarith only [b,ht]

end
end TwinJacobsthal.Pass115
