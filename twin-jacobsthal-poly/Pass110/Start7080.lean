import Pass110.Prefix00
import Pass110.Prefix01
import Pass110.Prefix02
import Pass110.Prefix03
import Pass110.Prefix04
import Pass110.Prefix05
import Pass110.Prefix06
import Pass110.Prefix07
import Pass110.Prefix08
import Pass110.Prefix09
import Pass110.Prefix10
import Pass110.Prefix11
import Pass110.Prefix12
import Pass110.Prefix13
import Pass110.Prefix14
import Pass110.Prefix15
import Pass110.Prefix16
import Pass110.Prefix17
import Pass110.Prefix18
import Pass110.Prefix19
import Pass110.Prefix20
import Pass110.Prefix21
import Pass110.Prefix22
import Pass110.Prefix23
import Pass110.Prefix24
import Pass110.Prefix25
import Pass110.Prefix26
import Pass110.Prefix27
import Pass106.Anchor
namespace Subcubic.Pass110
open Oppermann
set_option maxRecDepth 10000
theorem before7080 : Valid (56115/100000) 7080 ⟨63228144172/1000000000000,63228144956/1000000000000,true⟩ := by
  have h := valid_start (56115/100000)
  have h := band0 (by simpa only [show (1000000000000/1000000000000:ℚ) = 1 by norm_num] using h)
  have h := band256 h
  have h := band512 h
  have h := band768 h
  have h := band1024 h
  have h := band1280 h
  have h := band1536 h
  have h := band1792 h
  have h := band2048 h
  have h := band2304 h
  have h := band2560 h
  have h := band2816 h
  have h := band3072 h
  have h := band3328 h
  have h := band3584 h
  have h := band3840 h
  have h := band4096 h
  have h := band4352 h
  have h := band4608 h
  have h := band4864 h
  have h := band5120 h
  have h := band5376 h
  have h := band5632 h
  have h := band5888 h
  have h := band6144 h
  have h := band6400 h
  have h := band6656 h
  have h := band6912 h
  exact h
theorem normalized_7080 : (56115/100000:ℝ) < (1+113/100000)*(sieveDensity 7080*Real.log 7080) := by
  have hd : (63228144172/1000000000000:ℝ) ≤ sieveDensity 7080 := by
    rw [show (7080:ℝ) = ((7080:ℕ):ℝ) by norm_num,Pass106.density_nat]
    have ht := Rat.cast_le (K:=ℝ) |>.mpr before7080.low
    push_cast at ht
    exact ht
  have hl := (log_bounds 7080 (by decide)).1
  have hnum : (56115/100000:ℚ) < (1+113/100000)*((63228144172/1000000000000)*lowerLog 7080) := by decide +kernel
  have hpos : (0:ℚ) ≤ lowerLog 7080 := by decide +kernel
  have h := mul_le_mul hd hl (by exact_mod_cast hpos) (sieveDensity_pos 7080).le
  have hn : (56115/100000:ℝ) < (1+113/100000)*((63228144172/1000000000000)*(lowerLog 7080:ℝ)) := by
    have ht := (Rat.cast_lt (K:=ℝ)).mpr hnum
    push_cast at ht
    exact ht
  exact hn.trans_le (mul_le_mul_of_nonneg_left h (by norm_num))

theorem start_7080 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hb : p < 7080) :
    partialMertensProduct p 7080 < (1+113/100000)*Real.log 7080 / Real.log p := by
  have hh := before7080.history rfl p hp hp3 hb
  push_cast at hh
  have h := hh.trans_lt normalized_7080
  apply (lt_div_iff₀ (Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt))).mpr
  apply (mul_lt_mul_left (sieveDensity_pos _)).mp
  rw [← mul_assoc,Pass106.density_cancel (Nat.cast_nonneg _) (by exact_mod_cast hb.le)]
  linarith only [h]

end Subcubic.Pass110
