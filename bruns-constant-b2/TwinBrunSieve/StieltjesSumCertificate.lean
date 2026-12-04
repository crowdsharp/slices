import TwinBrunSieve.StieltjesSequence
import TwinBrunSieve.StieltjesSumData

/-! A numerical enclosure for the actual limit-defined first Stieltjes
constant, and removal of the coefficient premise in the small divisor range. -/
namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def rationalLogHarmonic (F : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 N, F k/(k : ℚ)

theorem logHarmonicSum_rational_bounds {N : ℕ} (hN : N ≤ 64) :
    (rationalLogHarmonic stieltjesLogLower N : ℝ) ≤ logHarmonicSum N ∧
    logHarmonicSum N ≤ (rationalLogHarmonic stieltjesLogUpper N : ℝ) := by
  unfold rationalLogHarmonic logHarmonicSum
  push_cast
  constructor
  · apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact div_le_div_of_nonneg_right
      (stieltjesLog_certified ⟨hk'.1,hk'.2.trans hN⟩).1 (Nat.cast_nonneg k)
  · apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact div_le_div_of_nonneg_right
      (stieltjesLog_certified ⟨hk'.1,hk'.2.trans hN⟩).2 (Nat.cast_nonneg k)

theorem stieltjes_log_sum_64_rational :
    (107597067643/12500000000 : ℚ) ≤ rationalLogHarmonic stieltjesLogLower 64 ∧
      rationalLogHarmonic stieltjesLogUpper 64 ≤ 860776541377/100000000000 := by
  unfold rationalLogHarmonic
  rw [stieltjes_lower_sum_64,stieltjes_upper_sum_64]
  norm_num

theorem stieltjes_log_sum_64 :
    (107597067643/12500000000 : ℝ) ≤ logHarmonicSum 64 ∧
      logHarmonicSum 64 ≤ 860776541377/100000000000 := by
  have h := logHarmonicSum_rational_bounds (N:=64) (by decide)
  have hl : (107597067643/12500000000 : ℝ) ≤
      (rationalLogHarmonic stieltjesLogLower 64 : ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr stieltjes_log_sum_64_rational.1
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
    exact hh
  have hu : (rationalLogHarmonic stieltjesLogUpper 64 : ℝ) ≤
      (860776541377/100000000000 : ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr stieltjes_log_sum_64_rational.2
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
    exact hh
  exact ⟨hl.trans h.1,h.2.trans hu⟩

end TwinBrunSieve
