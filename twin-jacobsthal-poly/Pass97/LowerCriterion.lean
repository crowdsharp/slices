import Pass96.CountReduction
import Subcubic.OddClosedSieve
import Subcubic.RankinEndpointLogs
import Subcubic.PowerDecayScalarBounds
import Oppermann.GammaEnclosure
import Migration419.RationalLog

namespace Subcubic.Pass97
open Pass95 Pass96 Oppermann

/-- The lower half of the existing Pass 96 count reduction, on one whole window. -/
def LowerRow (i : Fin 8) : Prop := ∀ x : ℝ, 1 ≤ x → inWindow i (X x) →
  2*(((windowTerms i).lowerSieve : ℝ)-((windowTerms i).remainder : ℝ))*countScale x ≤ siftedMass i x

/-- Sufficient scalar bounds for the closed-form lower sieve with the elementary
odd-board remainder. The internal sieve parameter can vary independently of the
parameters in the upper-deletion proof. -/
theorem closed_lower_row {i : Fin 8} {s K B : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    (hs : 2 ≤ s) (hs4 : s ≤ 4) (hK : 0 < K)
    (hbr : 0 < 2*Real.log (s-1) - 3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s))
    (hker : ∀ x : ℝ, 1 ≤ x → inWindow i (X x) →
      K/Real.log (X x) ≤ lowerSieveKernel Real.eulerMascheroniConstant (7/25000) 110
        (level i x) ((level i x)^s))
    (hrem : ∀ x : ℝ, 1 ≤ x → inWindow i (X x) →
      (4/9)*((level i x)^s)+8/9 ≤ B * countScale x)
    (hnum : 2*(((windowTerms i).lowerSieve : ℝ)-((windowTerms i).remainder : ℝ)) ≤
      weight i*((1-1/10^14)*K-B)) : LowerRow i := by
  intro x hx hi
  have hstart := window_start_le hi
  have hX : 1 < X x := lt_of_lt_of_le (by norm_num [windowStart]) hstart
  have hlog := Real.log_pos hX
  have hz := window_sifting_level i hi
  change 100003 < level i x at hz
  have hzp : 0 < level i x := by linarith
  have hz1 : 1 ≤ level i x := by linarith
  have hlogz := Real.log_pos (by linarith only [hz] : 1 < level i x)
  have hratio : Real.log ((level i x)^s)/Real.log (level i x) = s := by
    rw [Real.log_rpow hzp, mul_div_cancel_right₀ _ hlogz.ne']
  have hD : (level i x)^2 ≤ (level i x)^s := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hz1 hs
  have hw : 2 ≤ U x - X x := uniform_power_interval_width (base_large hx hstart) (by norm_num)
  have hboard := oddRealInterval_eq_board hX.le hw
  have hcard := oddRealInterval_card hX.le hw
  have hA := (board_card_bounds hx hstart).1
  have hder : 0 < derivative x := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hn : 0 < (board x).card := by
    exact_mod_cast (show (0:ℝ) < (board x).card by linarith only [hder,hA])
  have hraw := oddBoard_closed_lower hlower hform hM (firstOddIndex (X x))
    (oddIndexLimit (U x)-firstOddIndex (X x)) (hcard ▸ hn)
    (by linarith only [hz] : 285 ≤ level i x) hD (by rw [hratio]; exact hs4)
    (by norm_num : (0:ℝ)<7/25000) (by norm_num : (7/25000:ℝ) ≤ 1/74) (by norm_num : (0:ℝ)≤110)
    (window2_lower_coefficient hC).2 (odd_prime_admissible_of_partial_mertens hpartial
      (by norm_num) (by norm_num) (by linarith only [hz])) (by rw [hratio]; exact hbr)
  rw [← hboard, ← hcard] at hraw
  have hk := hker x hx hi
  have hmain := mul_le_mul (show (1-1/10^14)*derivative x ≤ 2*((board x).card:ℝ) by linarith only [hA])
    hk (div_nonneg hK.le hlog.le) (by positivity)
  have hrem' := hrem x hx hi
  change 2*((board x).card:ℝ)*_ - _ < ((siftedSet (board x) (level i x)).card:ℝ) at hraw
  have he : (1-1/10^14)*derivative x*(K/Real.log (X x)) = ((1-1/10^14)*K)*countScale x := by
    unfold derivative countScale X; ring
  rw [he] at hmain
  have hcount : ((1-1/10^14)*K-B)*countScale x ≤ ((siftedSet (board x) (level i x)).card:ℝ) := by
    linarith only [hraw, hmain, hrem']
  have hweight : 0 ≤ weight i := le_of_lt (by exact_mod_cast (window_arithmetic i).2.2.1)
  exact (mul_le_mul_of_nonneg_right hnum (scale_pos hx hstart).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcount hweight)

end Subcubic.Pass97
