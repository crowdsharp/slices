import Pass107.Density
import Pass97.ScalarBounds
import Pass97.ExtendedPolynomial

namespace Subcubic.Pass107
open Pass97 Pass95 Pass96 Oppermann

private noncomputable abbrev γ := Real.eulerMascheroniConstant
private noncomputable abbrev ε : ℝ := 7/25000

theorem extended_lower_row_at_epsilon {i : Fin 8} {s l m b K B : ℝ} {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂) (hform : PublishedExtendedSieveForms γ F f)
    (hM : TailDensity γ) (hpartial : PartialMertensInput 100000 ε)
    (hC : C₂ (7/25000) ≤ 110) (hs : 4 ≤ s) (hs6 : s ≤ 6)
    (hl : 0<l) (hm : m ≤ 1-1/(2*l^2)) (hm0 : 0<m) (hb0 : 0<b)
    (hb : b ≤ (2*(Real.log (s-1)+correction (s-4)) -
      3*Real.exp (-γ)*ε*110*Real.exp (2-s))/s)
    (hlog : ∀ x : ℝ, inWindow i (X x) → l ≤ Real.log (level i x))
    (hK : K * siftExponent i ≤ m*b) (hK0 : 0<K)
    (hrem : ∀ x : ℝ, 1 ≤ x → inWindow i (X x) →
      (4/9)*((level i x)^s)+8/9 ≤ B*countScale x)
    (hnum : (2*(((windowTerms i).lowerSieve:ℝ)-((windowTerms i).remainder:ℝ))-weight i/80)
        ≤ weight i*((399/400)*(1-1/10^14)*K-B)) : AdjustedRow i := by
  intro x hx hi
  let z := level i x
  let loss := ε*C₂ ε*Real.exp 2*sieveH s
  have hstart := window_start_le hi
  have hX : 1 < X x := lt_of_lt_of_le (by norm_num [windowStart]) hstart
  have hv := Real.log_pos hX
  have hz : 100003 < z := window_sifting_level i hi
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hs0 : 0<s := by linarith
  have hpoly := mul_le_mul_of_nonneg_left (extended_lower_polynomial hs)
    (by positivity : 0 ≤ 2*Real.exp γ)
  rw [← hform.lower_extended s hs hs6] at hpoly
  have hbound := scaled_sieveH_bound (by linarith : 2 ≤ s)
  have he1 := mul_le_mul (show ε*C₂ ε ≤ ε*110 by exact mul_le_mul_of_nonneg_left hC (by norm_num))
    hbound (mul_nonneg (Real.exp_pos _).le (sieveH_pos hs0).le) (by norm_num [ε])
  have heloss : Real.exp (-γ)*loss ≤ Real.exp (-γ)*(ε*110*(3*Real.exp (2-s)/s)) :=
    mul_le_mul_of_nonneg_left (by simpa only [loss, mul_assoc] using he1) (Real.exp_pos _).le
  have hmain := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos (-γ)).le
  rw [show Real.exp (-γ)*(2*Real.exp γ*((Real.log (s-1)+correction (s-4))/s)) =
      2*((Real.log (s-1)+correction (s-4))/s) by
    rw [Real.exp_neg]; field_simp; ring] at hmain
  have hnorm : b ≤ Real.exp (-γ)*(f s-loss) := by
    have h := sub_le_sub hmain heloss
    apply hb.trans
    convert h using 1 <;> ring
  have hfpos : 0 < f s-loss := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hb0.trans_le hnorm)
  have hsq := pow_le_pow_left₀ hl.le (hlog x hi) 2
  have hmf : m ≤ 1-1/(2*(Real.log z)^2) := hm.trans (sub_le_sub_left
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤2))) _)
  have hdens := (mul_le_mul_of_nonneg_left hmf (div_nonneg (Real.exp_pos (-γ)).le hzlog.le)).trans
    (hM z (by linarith only [hz])).le
  have hpair := (mul_le_mul_of_nonneg_left hnorm (div_nonneg hm0.le hzlog.le)).trans_eq
    (show (m/Real.log z)*(Real.exp (-γ)*(f s-loss)) = (Real.exp (-γ)/Real.log z*m)*(f s-loss) by ring)
  have hrawker := hpair.trans (mul_le_mul_of_nonneg_right hdens hfpos.le)
  have hker : K/Real.log (X x) ≤ ((400/399)*sieveDensity z)*(f s-loss) := by
    apply le_trans _ hrawker
    rw [show Real.log z = siftExponent i*Real.log (X x) from Real.log_rpow (zero_lt_one.trans hX) _]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hv (mul_pos (square_parameter_bounds i).2.2.2 hv)).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK hv.le
  have hw : 2 ≤ U x-X x := uniform_power_interval_width (base_large hx hstart) (by norm_num)
  have hcard := oddRealInterval_card hX.le hw
  have hA := (board_card_bounds hx hstart).1
  have hder : 0 < derivative x := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hn : 0 < (board x).card := by exact_mod_cast (show (0:ℝ) < (board x).card by linarith only [hder,hA])
  have hD : z^2 ≤ z^s := by simpa only [Real.rpow_two] using
    Real.rpow_le_rpow_of_exponent_le hz1 (show (2:ℝ)≤s by linarith)
  have hraw := oddBoard_linear_lower hlower (firstOddIndex (X x)) (oddIndexLimit (U x)-firstOddIndex (X x))
    (hcard ▸ hn) (by linarith only [hz] : 2<z) hD (by norm_num : 0<ε) (by norm_num : ε≤1/74)
    (odd_prime_admissible_of_partial_mertens hpartial (by norm_num) (by norm_num) (by linarith only [hz]))
  rw [← oddRealInterval_eq_board hX.le hw, ← hcard, Real.log_rpow hz0, mul_div_cancel_right₀ _ hzlog.ne'] at hraw
  change ((board x).card:ℝ)*(2*sieveDensity z)*(f s-loss)-_ < ((siftedSet (board x) z).card:ℝ) at hraw
  have hmass := mul_le_mul (show (1-1/10^14)*derivative x ≤ 2*((board x).card:ℝ) by linarith only [hA])
    hker (div_nonneg hK0.le hv.le) (by positivity)
  have he : (1-1/10^14)*derivative x*(K/Real.log (X x)) = ((1-1/10^14)*K)*countScale x := by
    unfold derivative countScale X; ring
  rw [he] at hmass
  have hrem' := hrem x hx hi
  change (4/9)*z^s+8/9 ≤ _ at hrem'
  have hcount : ((399/400)*(1-1/10^14)*K-B)*countScale x ≤ ((siftedSet (board x) z).card:ℝ) := by
    nlinarith only [hmass,hraw,hrem']
  have hweight : 0 ≤ weight i := le_of_lt (by exact_mod_cast (window_arithmetic i).2.2.1)
  exact (mul_le_mul_of_nonneg_right hnum (scale_pos hx hstart).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcount hweight)

end Subcubic.Pass107
