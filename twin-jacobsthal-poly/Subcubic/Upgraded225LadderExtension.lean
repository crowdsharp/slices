import Subcubic.Upgraded225LadderExtensionBlock1
import Subcubic.Upgraded225LadderExtensionBlock2

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_extension_P2 (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hx : 85939142283436634 ≤ x) (hhi : x ≤ 127451549925576716) :
    ∃ a : ℕ, InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  by_cases h1 : x ≤ (103385356540056257 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_extension_row_1 hgap hx h1
    exact ⟨1916605883962402487*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h2 : x ≤ (114638492573312485 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_extension_row_2 hgap (by linarith only [h1]) h2
    exact ⟨2418207423874507823*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h3 : x ≤ (121262596265603743 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_extension_row_3 hgap (by linarith only [h2]) h3
    exact ⟨2744008424080576241*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h4 : x ≤ (125106552519095002 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_extension_row_4 hgap (by linarith only [h3]) h4
    exact ⟨2943609036852618157*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  obtain ⟨q, _, _, hm, hp, _⟩ := ladder_extension_row_5 hgap (by linarith only [h4]) hhi
  exact ⟨3069209422444644533*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩

theorem ladder_extension_reaches_cutoff :
    (300000000000000000000000000000000000000 : ℝ) < (127451549925576716 : ℝ)^(9/4 : ℝ) := by
  apply lt_fractional_power_of_power_lt (m := 9) (n := 4) (by norm_num) (by norm_num)
  norm_num

end Subcubic.Upgraded225
