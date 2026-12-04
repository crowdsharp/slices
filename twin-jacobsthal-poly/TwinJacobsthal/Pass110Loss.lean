import TwinJacobsthal.Pass110RealCutoff
import TwinJacobsthal.Pass110Product
namespace TwinJacobsthal.Pass110
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107
noncomputable section

theorem density_at_ceil (z : ℝ) : LogDP.sieveDensity (roughPrimes ⌈z⌉₊)=sieveV z := by
  rw [Pass101.density_eq_V,sieveV,sieveV,Nat.ceil_natCast]

private theorem loss_factor {z : ℝ} (hz : 19≤z) {p : ℕ} (hp : p∈roughPrimes ⌈z⌉₊) :
    (sieveV p/sieveV z)*(1/normalizedJ (roughPrimes p) (z^11)-1) ≤
      (3/2)*(4/155921)*(Real.log p/Real.log z) := by
  have h := mem_roughPrimes.mp hp
  have hpr : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hpz : (p:ℝ)<z := Nat.lt_ceil.mp h.1
  have lp := Real.log_pos hpr
  have lz := Real.log_pos (show 1<z by linarith)
  let a := Real.log z/Real.log p
  have ha : 1≤a := (one_le_div lp).mpr (Real.log_le_log (by linarith) hpz.le)
  have hv := (Pass100.lower_both_global hz).1
  have hu := prime_product_upper h.2.2 h.2.1
  have scale : a*Real.log p=Real.log z := div_mul_cancel₀ _ lp.ne'
  have hratio : sieveV p/sieveV z≤(3/2)*a^2 := by
    apply (div_le_iff₀ (sieveV_pos _)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos lp)
    have hscale : (3/2)*a^2*sieveV z*(Real.log p)^2=(3/2)*(sieveV z*(Real.log z)^2) := by
      rw [←scale]; ring
    rw [hscale]; linarith only [hu,hv]
  have J := cubic_inverse_tail hpr ha
  unfold arithmetic at J; rw [level_eq hpr (by linarith : 0<z)] at J
  let e := 1/normalizedJ (roughPrimes p) (z^11)-1
  change a^3*e≤4/155921 at J
  have hpP (r : ℕ) (hr : r∈roughPrimes p) : 3≤r := by have := (mem_roughPrimes.mp hr).2.1; omega
  have jle := (normalizedJ_bounds hpP (z^11)).2
  have jpos : 0<normalizedJ (roughPrimes p) (z^11) := by
    have ht := (Pass108.top_boundary hpr (show 11≤11*a by linarith)).1
    unfold arithmetic at ht; rw [level_eq hpr (by linarith : 0<z)] at ht
    linarith
  have ep : 0≤e := sub_nonneg.mpr ((le_div_iff₀ jpos).mpr (by linarith))
  have b := mul_le_mul_of_nonneg_right hratio ep
  have inv : (Real.log p/Real.log z)*a=1 := by dsimp [a]; field_simp [lp.ne',lz.ne']
  change (sieveV p/sieveV z)*e≤_
  apply le_of_mul_le_mul_right _ (show 0<a by linarith)
  have B := mul_le_mul_of_nonneg_right b (show 0≤a by linarith)
  linarith only [B,J,inv]

def topLoss (z : ℝ) :=
  ∑ p ∈ roughPrimes ⌈z⌉₊,(2/(p:ℝ))*(sieveV p/sieveV z)*(1/normalizedJ (roughPrimes p) (z^11)-1)

/-- The entire prime sum in the upper-level Buchstab main-term loss at its
actual cutoff, including all small primes. -/
theorem top_baseline_loss {z : ℝ} (hz : 19≤z) : topLoss z≤79/1000000 := by
  have b := Finset.sum_le_sum (s:=roughPrimes ⌈z⌉₊) (fun p hp =>
    mul_le_mul_of_nonneg_left (loss_factor hz hp) (by positivity : 0≤2/(p:ℝ)))
  simp only [←mul_assoc] at b
  have he (p : ℕ) : 2/(p:ℝ)*(3/2)*(4/155921)*(Real.log p/Real.log z)=
      ((3/2)*(4/155921))*(2/(p:ℝ)*(Real.log p/Real.log z)) := by ring
  simp_rw [he] at b; rw [←Finset.mul_sum] at b
  have ht := mul_le_mul_of_nonneg_left (mass_real hz) (by norm_num : (0:ℝ)≤(3/2)*(4/155921))
  unfold topLoss; linarith only [b,ht]

end
end TwinJacobsthal.Pass110
