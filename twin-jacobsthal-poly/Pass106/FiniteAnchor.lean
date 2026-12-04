import Pass106.AnchorValues
namespace Subcubic.Pass106
open Oppermann
theorem anchored_density (hp : PartialMertensInput 100000 (7/25000))
    {z : ℝ} (hz : 100000 ≤ z) :
    (5601/10000:ℝ) < sieveDensity z * Real.log z := by
  have h := density_from_anchor (u:=1277) hp hz (by norm_num) (by linarith)
  have hf := mul_le_mul density_1277 log_1277 (by norm_num) (sieveDensity_pos _).le
  apply lt_of_le_of_lt _ h
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1+7/25000)).mpr
  exact le_trans (by norm_num) hf

end Subcubic.Pass106
