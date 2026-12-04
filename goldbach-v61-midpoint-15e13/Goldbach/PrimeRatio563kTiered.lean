import Goldbach.PrimeTable563k
import Goldbach.PrimeRatio100kTiered

/-! Exact inherited log ratios below 20000, with certified rational lower
bounds in five additional tiers. The tail upper endpoint remains 2. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace PrimeTable563k
open FixedPoint Logarithm RankinSeries

open PrimeTable100k (tailLower tailLower_sound)

def coarseRatio (p : ℕ) : Interval :=
  if p < 20000 then ratioKernel p else ⟨tailLower p,2*10^15⟩

theorem coarseRatio_sound {p : ℕ} (h5 : 5 ≤ p) (h100 : p < 563000) :
    Contains (10^15) (coarseRatio p) (Cutoff.ratio 20000 p) := by
  by_cases h : p < 20000
  · rw [coarseRatio,if_pos h,ratioKernel_eq h5 (by omega)]
    exact Evaluation.primeRatio_sound (by omega)
  · have hp : (20000 : ℝ) ≤ p := by exact_mod_cast (show 20000 ≤ p by omega)
    have hu : (p : ℝ) ≤ (20000 : ℝ)^2 := by
      have hlt : (p : ℝ) < 563000 := by exact_mod_cast h100
      nlinarith
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 20000)
    have hhi := Real.log_le_log (by linarith : (0 : ℝ) < p) hu
    rw [Real.log_pow] at hhi
    have h1 := tailLower_sound (show 20000 ≤ p by omega)
    have h2 : Cutoff.ratio 20000 p ≤ (2 : ℝ) := by
      unfold Cutoff.ratio
      exact (div_le_iff₀ hlog).mpr (by simpa using hhi)
    rw [coarseRatio,if_neg h]
    norm_num [Contains] at h1 ⊢
    constructor <;> nlinarith

def ratioBlock (b : ℕ) : List (ℕ × Interval) :=
  if b < 200 then CoefficientData.ratioBlock b else
    (sourceBlock b).map (fun p => (p,coarseRatio p))

theorem ratio_block_certificate (b : ℕ) (hb : b < 5630) :
    ratioBlock b = (sourceBlock b).map (fun p => (p,coarseRatio p)) := by
  by_cases h : b < 200
  · rw [ratioBlock,if_pos h,CoefficientData.ratio_block_certificate b h]
    rw [← sourceBlock_eq_old b h]
    apply List.map_congr_left
    intro p hp
    have hd := (mem_sourceBlock hb).mp hp
    simp only [coarseRatio,if_pos (show p < 20000 by omega)]
  · rw [ratioBlock,if_neg h]

def ratioPrefix : ℕ → List (ℕ × Interval)
  | 0 => []
  | n+1 => ratioPrefix n ++ ratioBlock n

theorem ratioPrefix_eq {n : ℕ} (hn : n ≤ 5630) :
    ratioPrefix n = (PrimeTable.blockPrefix sourceBlock n).map (fun p => (p,coarseRatio p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratioPrefix,PrimeTable.blockPrefix,List.map_append,ih (by omega),ratio_block_certificate n (by omega)]

end PrimeTable563k
end Goldbach
