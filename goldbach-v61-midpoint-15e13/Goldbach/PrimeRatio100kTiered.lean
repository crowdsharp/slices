import Goldbach.PrimeTable100k
import Goldbach.PrimeRatioAssembly

/-! Exact inherited log ratios below 20000, with certified rational lower
bounds in five additional tiers. The tail upper endpoint remains 2. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace PrimeTable100k
open FixedPoint Logarithm RankinSeries

theorem ratio_lower_of_power {p B a b : ℕ} (hp : B ≤ p) (hB : 0 < B) (hb : 0 < b)
    (hpow : (20000 : ℕ)^a ≤ B^b) : (a : ℝ)/b ≤ Cutoff.ratio 20000 p := by
  have hpowR : (20000 : ℝ)^a ≤ (B : ℝ)^b := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ)<20000) a) hpowR
  rw [Real.log_pow,Real.log_pow] at hlog
  have hmono := Real.log_le_log (by exact_mod_cast hB : (0 : ℝ)<B)
    (by exact_mod_cast hp : (B : ℝ)≤p)
  have hm := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg b : (0 : ℝ)≤b)
  have hbound : (a : ℝ)*Real.log 20000 ≤ (b : ℝ)*Real.log (p : ℝ) := hlog.trans hm
  have hbR : (0 : ℝ)<b := by exact_mod_cast hb
  have hd : ((a : ℝ)*Real.log 20000)/b ≤ Real.log (p : ℝ) :=
    (div_le_iff₀ hbR).mpr (by nlinarith only [hbound])
  unfold Cutoff.ratio
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<20000))).mpr
  convert hd using 1
  ring

theorem tier_power_certificate :
    (20000 : ℕ)^26 ≤ 30000^25 ∧ (20000 : ℕ)^16 ≤ 40000^15 ∧
    (20000 : ℕ)^12 ≤ 50000^11 ∧ (20000 : ℕ)^11 ≤ 60000^10 ∧
    (20000 : ℕ)^9 ≤ 70000^8 := by norm_num

def tailLower (p : ℕ) : ℤ :=
  if 70000 ≤ p then 1125000000000000 else
  if 60000 ≤ p then 1100000000000000 else
  if 50000 ≤ p then 1090909090909090 else
  if 40000 ≤ p then 1066666666666666 else
  if 30000 ≤ p then 1040000000000000 else 1000000000000000

theorem tailLower_sound {p : ℕ} (hp : 20000 ≤ p) :
    (tailLower p : ℝ)/(10^15 : ℝ) ≤ Cutoff.ratio 20000 p := by
  unfold tailLower
  split_ifs with h70 h60 h50 h40 h30
  · have h := ratio_lower_of_power h70 (by norm_num) (by norm_num) tier_power_certificate.2.2.2.2
    norm_num at h ⊢
    exact h
  · have h := ratio_lower_of_power h60 (by norm_num) (by norm_num) tier_power_certificate.2.2.2.1
    norm_num at h ⊢
    exact h
  · have h := ratio_lower_of_power h50 (by norm_num) (by norm_num) tier_power_certificate.2.2.1
    norm_num at h ⊢
    linarith
  · have h := ratio_lower_of_power h40 (by norm_num) (by norm_num) tier_power_certificate.2.1
    norm_num at h ⊢
    linarith
  · have h := ratio_lower_of_power h30 (by norm_num) (by norm_num) tier_power_certificate.1
    norm_num at h ⊢
    exact h
  · have h := ratio_lower_of_power hp (by norm_num) (by norm_num) (by norm_num : (20000 : ℕ)^1≤20000^1)
    norm_num at h ⊢
    exact h

def coarseRatio (p : ℕ) : Interval :=
  if p < 20000 then ratioKernel p else ⟨tailLower p,2*10^15⟩

theorem coarseRatio_sound {p : ℕ} (h5 : 5 ≤ p) (h100 : p < 100000) :
    Contains (10^15) (coarseRatio p) (Cutoff.ratio 20000 p) := by
  by_cases h : p < 20000
  · rw [coarseRatio,if_pos h,ratioKernel_eq h5 (by omega)]
    exact Evaluation.primeRatio_sound (by omega)
  · have hp : (20000 : ℝ) ≤ p := by exact_mod_cast (show 20000 ≤ p by omega)
    have hu : (p : ℝ) ≤ (20000 : ℝ)^2 := by
      have hlt : (p : ℝ) < 100000 := by exact_mod_cast h100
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

theorem ratio_block_certificate (b : ℕ) (hb : b < 1000) :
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

theorem ratioPrefix_eq {n : ℕ} (hn : n ≤ 1000) :
    ratioPrefix n = (PrimeTable.blockPrefix sourceBlock n).map (fun p => (p,coarseRatio p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratioPrefix,PrimeTable.blockPrefix,List.map_append,ih (by omega),ratio_block_certificate n (by omega)]

end PrimeTable100k
end Goldbach
