import Subcubic.RankinEndpointLogs

namespace Subcubic.Pass102
open Oppermann

def factor : Fin 3 → ℚ
  | 0 => 1/2
  | 1 => 2/3
  | 2 => 63/64

def loss : Fin 3 → ℚ
  | 0 => 69315/100000
  | 1 => 41/100
  | 2 => 1/63

theorem factor_range (i : Fin 3) : 0 < (factor i:ℝ) ∧ (factor i:ℝ)<1 := by
  fin_cases i <;> norm_num [factor]

theorem log_factor (i : Fin 3) : -(loss i:ℝ) ≤ Real.log (factor i:ℝ) := by
  fin_cases i
  · norm_num [loss,factor,Real.log_div]
    linarith only [Window2.log_two_bounds.2]
  · have h : Real.log (3/2) < 41/100 := by
      have h := Oppermann.log_bounds_from_series (x := 3/2) (L := 0) (U := 41/100) 8
      exact (h (by norm_num; rw [abs_of_pos (by norm_num)]; norm_num)
        (by norm_num [Finset.sum_range_succ]; rw [abs_of_pos (by norm_num)]; norm_num)
        (by norm_num [Finset.sum_range_succ]; rw [abs_of_pos (by norm_num)]; norm_num)).2
    change -(loss (1:Fin 3):ℝ) ≤ Real.log (factor (1:Fin 3):ℝ)
    rw [show (factor 1:ℝ)=(3/2:ℝ)⁻¹ by norm_num [factor],Real.log_inv]
    norm_num [loss] at *; linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(64/63:ℝ))
    change -(loss (2:Fin 3):ℝ) ≤ Real.log (factor (2:Fin 3):ℝ)
    rw [show (factor 2:ℝ)=(64/63:ℝ)⁻¹ by norm_num [factor],Real.log_inv]
    norm_num [loss] at *; linarith

theorem cutoff_from_log {W : ℝ} (hw : 0<W) :
    ((28/10:ℝ)≤Real.log W → 15≤W) ∧ ((49/10:ℝ)≤Real.log W → 121≤W) := by
  have h (n : ℕ) : Real.log ((2:ℝ)^n)=(n:ℝ)*Real.log 2 := Real.log_pow ..
  constructor
  · intro hl
    apply le_trans (by norm_num : (15:ℝ)≤2^4)
    apply (Real.log_le_log_iff (by positivity) hw).mp
    rw [h]; norm_num only [Nat.cast_ofNat]; linarith only [hl,Window2.log_two_bounds.2]
  · intro hl
    apply le_trans (by norm_num : (121:ℝ)≤2^7)
    apply (Real.log_le_log_iff (by positivity) hw).mp
    rw [h]; norm_num only [Nat.cast_ofNat]; linarith only [hl,Window2.log_two_bounds.2]

end Subcubic.Pass102
