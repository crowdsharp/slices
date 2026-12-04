import Subcubic.Upgraded225MicroBlock1
import Subcubic.Upgraded225MicroBlock2
import Subcubic.Upgraded225MicroBlock3
import Subcubic.Upgraded225MicroBlock4
import Subcubic.Upgraded225MicroBlock5
import Subcubic.Upgraded225MicroBlock6
import Subcubic.Upgraded225MicroBlock7
import Subcubic.Upgraded225MicroBlock8
import Subcubic.OddBridges

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem micro_prime {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 106) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval (9/4) x p := by
  by_cases h1 : x ≤ (269/20 : ℝ)
  · exact micro_block_1 (by simpa using hx) h1
  by_cases h2 : x ≤ (2733/100 : ℝ)
  · exact micro_block_2 (by linarith only [h1]) h2
  by_cases h3 : x ≤ (208/5 : ℝ)
  · exact micro_block_3 (by linarith only [h2]) h3
  by_cases h4 : x ≤ (1121/20 : ℝ)
  · exact micro_block_4 (by linarith only [h3]) h4
  by_cases h5 : x ≤ (7071/100 : ℝ)
  · exact micro_block_5 (by linarith only [h4]) h5
  by_cases h6 : x ≤ (8543/100 : ℝ)
  · exact micro_block_6 (by linarith only [h5]) h6
  by_cases h7 : x ≤ (10013/100 : ℝ)
  · exact micro_block_7 (by linarith only [h6]) h7
  exact micro_block_8 (by linarith only [h7]) (by simpa using hhi)

theorem micro_P2 {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 106) :
    ∃ a : ℕ, InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  obtain ⟨p, hp, ho, hm⟩ := micro_prime hx hhi
  exact ⟨p, hm, odd_prime_is_odd_squarefree_almost_prime hp ho⟩

end Subcubic.Upgraded225
