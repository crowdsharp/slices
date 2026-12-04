import Goldbach.PrimeTable32k
import Goldbach.PrimeRatioAssembly

/-! Reuse the certified log ratios below 20000. Between 20000 and 32000,
[1,2] is a proved enclosure for log(p)/log(20000), not an exact log row. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace PrimeTable32k
open FixedPoint Logarithm RankinSeries

def coarseRatio (p : ℕ) : Interval :=
  if p < 20000 then ratioKernel p else ⟨10^15,2*10^15⟩

theorem coarseRatio_sound {p : ℕ} (h5 : 5 ≤ p) (h32 : p < 32000) :
    Contains (10^15) (coarseRatio p) (Cutoff.ratio 20000 p) := by
  by_cases h : p < 20000
  · rw [coarseRatio,if_pos h,ratioKernel_eq h5 (by omega)]
    exact Evaluation.primeRatio_sound (by omega)
  · have hp : (20000 : ℝ) ≤ p := by exact_mod_cast (show 20000 ≤ p by omega)
    have hu : (p : ℝ) ≤ (20000 : ℝ)^2 := by
      have hlt : (p : ℝ) < 32000 := by exact_mod_cast h32
      nlinarith
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 20000)
    have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 20000) hp
    have hhi := Real.log_le_log (by linarith : (0 : ℝ) < p) hu
    rw [Real.log_pow] at hhi
    have h1 : (1 : ℝ) ≤ Cutoff.ratio 20000 p := by
      unfold Cutoff.ratio
      exact (le_div_iff₀ hlog).mpr (by simpa using hlo)
    have h2 : Cutoff.ratio 20000 p ≤ (2 : ℝ) := by
      unfold Cutoff.ratio
      exact (div_le_iff₀ hlog).mpr (by simpa using hhi)
    rw [coarseRatio,if_neg h]
    norm_num [Contains]
    constructor <;> nlinarith

def ratioBlock (b : ℕ) : List (ℕ × Interval) :=
  if b < 200 then CoefficientData.ratioBlock b else
    (sourceBlock b).map (fun p => (p,⟨10^15,2*10^15⟩))

theorem ratio_block_certificate (b : ℕ) (hb : b < 320) :
    ratioBlock b = (sourceBlock b).map (fun p => (p,coarseRatio p)) := by
  by_cases h : b < 200
  · rw [ratioBlock,if_pos h,CoefficientData.ratio_block_certificate b h]
    rw [← sourceBlock_eq_old b h]
    apply List.map_congr_left
    intro p hp
    have hd := (mem_sourceBlock hb).mp hp
    simp only [coarseRatio,if_pos (show p < 20000 by omega)]
  · rw [ratioBlock,if_neg h]
    apply List.map_congr_left
    intro p hp
    have hd := (mem_sourceBlock hb).mp hp
    simp only [coarseRatio,if_neg (show ¬p < 20000 by omega)]

def ratioPrefix : ℕ → List (ℕ × Interval)
  | 0 => []
  | n+1 => ratioPrefix n ++ ratioBlock n

theorem ratioPrefix_eq {n : ℕ} (hn : n ≤ 320) :
    ratioPrefix n = (PrimeTable.blockPrefix sourceBlock n).map (fun p => (p,coarseRatio p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratioPrefix,PrimeTable.blockPrefix,List.map_append,ih (by omega),ratio_block_certificate n (by omega)]

end PrimeTable32k
end Goldbach
