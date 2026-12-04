import Pass71Logs
import TwinBrunSieve.ModSixPrimeTails

namespace TwinBrunSieve.Certificate72
open Certificate71

theorem terminal_error :
    |manuscriptS1-manuscriptS1Partial 1800005| ≤ (592592/10^11:ℝ) ∧
    |manuscriptS2-manuscriptS2Partial 1800005| ≤ (380741/10^9:ℝ) := by
  have ha : 1 ≤ Real.log (1800001:ℝ) := by
    have h := (log_bounds (n:=1800001) (by decide)).1
    have hn : 1000000000000 ≤ logLo 1800001 := by decide +kernel
    change _/1000000000000 ≤ _ at h
    have hr : (1000000000000:ℝ) ≤ logLo 1800001 := by exact_mod_cast hn
    linarith only [h,hr]
  have hb : Real.log (1800001:ℝ) ≤ Real.log 1800005 := Real.log_le_log (by norm_num) (by norm_num)
  have hc : Real.log (1800005:ℝ) ≤ 15 := by
    have h := (log_bounds (n:=1800005) (by decide)).2
    have hn : logHi 1800005 ≤ 15000000000000 := by decide +kernel
    have hr : (logHi 1800005:ℝ) ≤ 15000000000000 := by exact_mod_cast hn
    change _ ≤ _/1000000000000 at h
    linarith only [h,hr]
  have h₁ := manuscriptS1_modSix_tail_bound (N:=1800005) (by decide) (by decide) ha
  have h₂ := manuscriptS2_modSix_tail_bound (N:=1800005) (by decide) (by decide) ha
  unfold logTailPrimitive1 primeTailRatio at h₁
  unfold logTailPrimitive2 primeTailRatio at h₂
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at h₁ h₂
  have hq1 := pow_le_pow_left₀ (le_trans (by norm_num) ha) (hb.trans hc) 2
  have hq2 := pow_le_pow_left₀ (le_trans (by norm_num) (ha.trans hb)) hc 2
  constructor
  · linarith only [h₁,hb,hc]
  · linarith only [h₂,hb,hc,hq1,hq2]

end TwinBrunSieve.Certificate72


