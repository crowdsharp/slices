import Pass95.CountAssembly
import Subcubic.FullSquareLoss
import Subcubic.SquarefreeRichert

namespace Subcubic.Pass96
open Pass95 Oppermann

noncomputable abbrev X (x : ℝ) := x ^ (9/4 : ℝ)
noncomputable abbrev U (x : ℝ) := (x+1) ^ (9/4 : ℝ)-1
noncomputable abbrev derivative (x : ℝ) := (9/4 : ℝ)*x^((9/4 : ℝ)-1)
noncomputable abbrev board (x : ℝ) := powerOddInterval (9/4) x
noncomputable abbrev rho : ℝ := 1+1/10^14
noncomputable abbrev level (i : Fin 8) (x : ℝ) := X x ^ siftExponent i
noncomputable abbrev kTwo (i : Fin 8) : ℝ := (windowTerms i).k₂
noncomputable abbrev weight (i : Fin 8) : ℝ := (windowTerms i).weight
noncomputable abbrev top (i : Fin 8) (x : ℝ) := X x ^ (1/kTwo i)

theorem window_start_le {i : Fin 8} {v : ℝ} (h : inWindow i v) : windowStart ≤ v := by
  fin_cases i <;> first | exact h.1 | (exact le_trans (by norm_num [windowStart]) h.1) |
    (exact le_trans (by norm_num [windowStart]) h)

theorem base_large {x : ℝ} (hx : 1 ≤ x) (hs : windowStart ≤ X x) : (7*10^16 : ℝ) < x := by
  have hcut : (7*10^16 : ℝ) ^ (9/4 : ℝ) < windowStart := by
    apply fractional_power_lt_of_power_lt (m := 9) (n := 4) <;> norm_num [windowStart]
  exact (Real.rpow_lt_rpow_iff (by norm_num) (by linarith) (by norm_num : (0:ℝ)<9/4)).mp
    (hcut.trans_le hs)

theorem board_card_bounds {x : ℝ} (hx : 1 ≤ x) (hs : windowStart ≤ X x) :
    (1-1/10^14)*derivative x/2 ≤ (board x).card ∧
      ((board x).card : ℝ) ≤ rho*derivative x/2 := by
  have hb := base_large hx hs
  have hd := power_derivative_large hb (by norm_num : (2:ℝ) ≤ 9/4)
  have hi := uniform_power_increment_bounds hb (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)
  have hw := uniform_power_interval_width hb (by norm_num : (2:ℝ) ≤ 9/4)
  have hc := abs_le.mp (oddRealInterval_card_error
    (by unfold X windowStart at hs; linarith only [hs] : 1 ≤ X x) hw)
  simp only [X] at hc
  constructor <;> simp only [board, powerOddInterval, derivative, rho] <;> linarith only [hd, hi.1, hi.2, hc.1, hc.2]

theorem board_log_size {i : Fin 8} {x : ℝ} (hx : 1 ≤ x) (hi : inWindow i (X x))
    {a : ℕ} (ha : a ∈ board x) : Real.log a ≤ (3-weight i)*Real.log (top i x) := by
  have hs := window_start_le hi
  have hb := base_large hx hs
  have h4 : 4 ≤ X x := le_trans (by norm_num [windowStart]) hs
  have hX : 1 < X x := by linarith only [h4]
  have hw := uniform_power_interval_width hb (by norm_num : (2:ℝ) ≤ 9/4)
  change 2 ≤ U x - X x at hw
  have hup : 0 < U x := by linarith only [hw,h4]
  have hr := log_ratio_of_close_endpoints h4 hup (uniform_power_endpoint_ratio hb (by norm_num))
  have hlog := Real.log_pos hX
  have hpos : (0:ℝ)<a := (lt_trans (by linarith only [h4] : 0 < X x) (mem_powerOddInterval.mp ha).1.1)
  have ha' := Real.log_le_log hpos (mem_powerOddInterval.mp ha).1.2.le
  have hk : 0 < kTwo i := by fin_cases i <;> norm_num [kTwo, windowTerms]
  have hroundQ := (window_arithmetic i).1
  have hround : weight i ≤ 3-kTwo i*rho := by
    simpa only [weight, kTwo, rho, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hroundQ
  have hylog : Real.log (top i x) = (1/kTwo i)*Real.log (X x) :=
    Real.log_rpow (by linarith only [h4]) _
  have hlogy : 0 ≤ Real.log (top i x) := by rw [hylog]; positivity
  calc
    Real.log a ≤ rho * Real.log (X x) := ha'.trans ((div_lt_iff₀ hlog).mp hr).le
    _ = (kTwo i*rho)*Real.log (top i x) := by rw [hylog]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hround]) hlogy

end Subcubic.Pass96
