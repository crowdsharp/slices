import Subcubic.Upgraded225LadderBaseBlock1
import Subcubic.Upgraded225LadderBaseBlock2
import Subcubic.Upgraded225LadderBaseBlock3

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_base_P2 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hx : 2026533621420 ≤ x) (hhi : x ≤ 85939142283436634) :
    ∃ a : ℕ, InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  by_cases h1 : x ≤ (234086098362038 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_1 hgap hx h1
    exact ⟨3152000220641*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h2 : x ≤ (3277169828431820 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_2 hgap (by linarith only [h1]) h2
    exact ⟨1194988483649189*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h3 : x ≤ (13969612945628685 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_3 hgap (by linarith only [h2]) h3
    exact ⟨31200095784006553*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h4 : x ≤ (31600873073553063 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_4 hgap (by linarith only [h3]) h4
    exact ⟨195800601106041119*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h5 : x ≤ (49603565135613833 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_5 hgap (by linarith only [h4]) h5
    exact ⟨540001657800113401*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h6 : x ≤ (64164086641960974 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_6 hgap (by linarith only [h5]) h6
    exact ⟨963602958252202357*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h7 : x ≤ (73995225534353522 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_7 hgap (by linarith only [h6]) h7
    exact ⟨1328004076960278881*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h8 : x ≤ (80205005112644289 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_8 hgap (by linarith only [h7]) h8
    exact ⟨1592004887440334321*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  by_cases h9 : x ≤ (83773097482625274 : ℝ)
  · obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_9 hgap (by linarith only [h8]) h9
    exact ⟨1755805390306368719*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩
  obtain ⟨q, _, _, hm, hp, _⟩ := ladder_base_row_10 hgap (by linarith only [h9]) hhi
  exact ⟨1859605708972390517*q, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm, hp⟩

theorem ladder_base_reaches_cutoff :
    (126000000000000000000000000000000000000 : ℝ) < (85939142283436634 : ℝ)^(9/4 : ℝ) := by
  apply lt_fractional_power_of_power_lt (m := 9) (n := 4) (by norm_num) (by norm_num)
  norm_num

end Subcubic.Upgraded225
