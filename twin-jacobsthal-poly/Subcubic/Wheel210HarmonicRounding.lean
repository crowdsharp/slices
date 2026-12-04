import Subcubic.Wheel210HarmonicBlocks

/-! Integer downward rounding gives exact, kernel-checkable lower bounds. -/
namespace Subcubic.Wheel210
open scoped BigOperators

def scaledResidueBlock (scale Q k : ℕ) : ℕ :=
  ∑ r ∈ unitResidues Q, scale / (k*Q+r)

def scaledResiduePrefix (scale Q M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, scaledResidueBlock scale Q k

theorem scaledResidueBlock_lower (scale Q k : ℕ) (hs : 0 < scale) :
    (scaledResidueBlock scale Q k : ℝ)/scale ≤ residueHarmonic Q k := by
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  simp only [scaledResidueBlock, Nat.cast_sum, Finset.sum_div, residueHarmonic]
  apply Finset.sum_le_sum
  intro r hr
  have hd : (0 : ℝ) < (k*Q+r : ℕ) := by
    exact_mod_cast (show 0 < k*Q+r from lt_of_lt_of_le
      (mem_unitResidues.mp hr).1 (Nat.le_add_left r (k*Q)))
  have ht := div_le_div_of_nonneg_right
    (Nat.cast_div_le (m := scale) (n := k*Q+r) :
      ((scale/(k*Q+r) : ℕ) : ℝ) ≤ (scale : ℝ)/(k*Q+r : ℕ)) hsR.le
  have he : ((scale : ℝ)/(k*Q+r : ℕ))/scale = ((k*Q+r : ℕ) : ℝ)⁻¹ := by
    rw [div_right_comm, div_self hsR.ne', one_div]
  rwa [he] at ht

theorem scaledResiduePrefix_lower (scale Q M : ℕ) (hs : 0 < scale) :
    (scaledResiduePrefix scale Q M : ℝ)/scale ≤ residueHarmonicPrefix Q M := by
  simp only [scaledResiduePrefix, Nat.cast_sum, Finset.sum_div, residueHarmonicPrefix]
  exact Finset.sum_le_sum (fun k _ => scaledResidueBlock_lower scale Q k hs)

end Subcubic.Wheel210
