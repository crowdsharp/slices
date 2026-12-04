import Pass110.Start7080
import Pass110.JumpScan
namespace Subcubic.Pass110
open Oppermann
set_option maxRecDepth 10000

theorem initialLedger : LedgerValid 7080 ⟨63228144172000000,63228144956000000,8865029162725713441,8865029208548318794,561150000000000000000000000000000000,true⟩ := by
  have hlow := (Rat.cast_le (K:=ℝ)).mpr before7080.low
  have hhigh := (Rat.cast_le (K:=ℝ)).mpr before7080.high
  have he : ((exactDensity 7080:ℚ):ℝ) = sieveDensity 7080 := (Pass106.density_nat 7080).symm
  change _ ≤ ((exactDensity 7080:ℚ):ℝ) at hlow
  change ((exactDensity 7080:ℚ):ℝ) ≤ _ at hhigh
  rw [he] at hlow hhigh
  push_cast at hlow hhigh
  have hl : (8865029162725713441/10^18:ℚ) ≤ lowerLog 7080 := by decide +kernel
  have hu : upperLog 7080 ≤ (8865029208548318794/10^18:ℚ) := by decide +kernel
  have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at hl' hu'
  obtain ⟨hll,hlu⟩ := log_bounds 7080 (by decide)
  constructor
  · norm_num [val,precision] at hlow ⊢; exact hlow
  · norm_num [val,precision] at hhigh ⊢; exact hhigh
  · have hh := hl'.trans hll; norm_num [val,precision] at hh ⊢; exact hh
  · have hh := hlu.trans hu'; norm_num [val,precision] at hh ⊢; exact hh
  · intro p hp h3 hlt
    have ht := before7080.history rfl p hp h3 hlt
    norm_num [productVal,precision] at ht ⊢
    exact ht
  · intro _ q _ h1 h2; omega

end Subcubic.Pass110
