import TwinJacobsthal.Pass158FiniteCount
import TwinJacobsthal.Pass159ShiftedSupport

namespace TwinJacobsthal.Pass159
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

open Pass128 Pass102.DPMesh

/-- The Pass158 finite count also follows for any coordinatewise larger
prime support. The full divisor remainder includes the unit divisor. -/
theorem shifted_count_at_2201_div_512 {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (e : ℕ ↪ ℕ) (hq : ∀ p ∈ strictSievePrimes z, (e p).Prime)
    (hup : ∀ p ∈ strictSievePrimes z, p ≤ e p) (A : ℕ → Finset ℕ)
    (hres : ∀ p ∈ (strictSievePrimes z).map e, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ (strictSievePrimes z).map e, (A p).card ≤ 2)
    (L : ℕ) (hL : z^(2201/512:ℝ) ≤ L) :
    (36/10^5:ℝ)*(L:ℝ)*sieveV z-1 ≤
      (((Finset.range L).filter fun t => ∀ p ∈ (strictSievePrimes z).map e, t%p ∉ A p).card:ℝ) := by
  let Q := strictSievePrimes z
  obtain ⟨w, hw, hm, hr⟩ := Pass158.certified_weights_at_row hlog hz
    (i:=4402) (cap:=31455000000) (by decide) (by decide) (by decide +kernel) (by norm_num)
  have hl : lower 4402 = 31817383743 := by decide +kernel
  change sieveV z*(((lower 4402:ℝ)-31455000000)/D) ≤ _ at hm
  rw [hl] at hm
  have hmain : sieveV z*(36/10^5+1/10^10) ≤
      (sieveMain Q w (fun p => 2/(p:ℚ)):ℝ) := by
    exact (mul_le_mul_of_nonneg_left (by norm_num [D]) (sieveV_pos z).le).trans hm
  have hnon : 0 ≤ sieveMain Q w (fun p => 2/(p:ℚ)) := by
    exact_mod_cast (mul_nonneg (sieveV_pos z).le (by norm_num : (0:ℝ) ≤ 36/10^5+1/10^10)).trans hmain
  have hbase (p : ℕ) (hp : p ∈ Q) : 5 ≤ p := (mem_strictSievePrimes z p |>.mp hp).2.1
  have hcount := shifted_interval_count e Q A w hw hq hbase hup hres hcard hnon L
  have hreal : (L:ℝ)*(sieveMain Q w (fun p => 2/(p:ℚ)):ℝ) -
      (sieveRemainder Q w (fun _ => 2):ℝ) ≤
        (((Finset.range L).filter fun t => ∀ p ∈ Q.map e, t%p ∉ A p).card:ℝ) := by
    exact_mod_cast hcount
  have hℓ : z^((4402:ℝ)/1024) ≤ (L:ℝ) := by
    rwa [show (4402:ℝ)/1024 = 2201/512 by norm_num]
  have hlim := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hℓ (sieveV_pos z).le) (by norm_num : (0:ℝ) ≤ 10^10)
  have hmul := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg L)
  change (sieveRemainder Q w (fun _ => 2):ℝ) ≤
    z^((4402:ℝ)/1024)*sieveV z/10^10+1 at hr
  linarith only [hmul,hlim,hr,hreal]

theorem shifted_count_pos_at_2201_div_512 {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (e : ℕ ↪ ℕ) (hq : ∀ p ∈ strictSievePrimes z, (e p).Prime)
    (hup : ∀ p ∈ strictSievePrimes z, p ≤ e p) (A : ℕ → Finset ℕ)
    (hres : ∀ p ∈ (strictSievePrimes z).map e, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ (strictSievePrimes z).map e, (A p).card ≤ 2)
    (L : ℕ) (hL : z^(2201/512:ℝ) ≤ L) :
    0 < ((Finset.range L).filter fun t => ∀ p ∈ (strictSievePrimes z).map e, t%p ∉ A p).card := by
  have hl : 0 ≤ Real.log z := by linarith
  have hz0 : 0 < z := by linarith
  have hz19 : 19 ≤ z := by
    have h := (Real.le_log_iff_exp_le hz0).mp (show 20 ≤ Real.log z by linarith)
    linarith only [h, Real.add_one_le_exp (20:ℝ)]
  have hVz : (2:ℝ) ≤ sieveV z*(Real.log z)^2 := by
    have h := (Pass100.lower_both_global hz19).1
    linarith only [h]
  have htay := Real.pow_div_factorial_le_exp (Real.log z) hl 3
  norm_num [Nat.factorial,Real.exp_log hz0] at htay
  have hpow : z ≤ z^(2201/512:ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hz.le
      (by norm_num : (1:ℝ) ≤ 2201/512))
  have hlower : (Real.log z)^3/6 ≤ (L:ℝ) := htay.trans (hpow.trans hL)
  have hm := mul_le_mul_of_nonneg_right hlower (sieveV_pos z).le
  have hn := mul_le_mul_of_nonneg_left hVz hl
  have hscale : Real.log z/3 ≤ (L:ℝ)*sieveV z := by nlinarith only [hm,hn]
  have hcoef := mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 36/10^5)
  have hpos : (0:ℝ) < (36/10^5)*(L:ℝ)*sieveV z-1 := by linarith only [hcoef,hlog]
  exact_mod_cast hpos.trans_le (shifted_count_at_2201_div_512 hlog hz e hq hup A hres hcard L hL)

end
end TwinJacobsthal.Pass159
