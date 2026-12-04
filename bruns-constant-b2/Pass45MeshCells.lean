import Pass44MeshEvaluator
import Pass43CellEvaluator

namespace TwinBrunSieve.Certificate45
open Certificate43 Certificate44
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer expression bounding the integral on mesh cell k to k+1. -/
def meshCellUpper (k L U Q : ℤ) : Box :=
  cellUpperEval candidateScale (meshV k) (meshV (k+1))
    (exactScaled L) (exactScaled U) (exactScaled Q)

/-- A finite certificate, containing only decidable integer comparisons.
The left slope lower bound is unnecessary for the upper-integral conclusion. -/
abbrev MeshCellCheck (k L U Q upper : ℤ) : Prop :=
  1 ≤ k ∧ k ≤ 9999 ∧
  0 < (meshSin k).lo ∧ 0 < (meshSin (k+1)).lo ∧
  0 < (mul candidateScale (meshSin (k+1)) (meshSin (k+1))).lo ∧
  0 < (meshV (k+1)).lo ∧
  L ≤ (meshProfile (k+1)).lo ∧ (meshProfile k).hi ≤ U ∧
  (meshRatio (k+1)).hi ≤ Q ∧ 0 ≤ L ∧ U ≤ candidateScale ∧ Q ≤ 0 ∧
  0 < (sub (point candidateScale 1) (meshV k)).lo ∧
  (meshCellUpper k L U Q).hi ≤ upper

/-- Passing the finite integer check proves a bound on the actual analytic integral. -/
theorem meshCellCheck_integral_bound {k L U Q upper : ℤ}
    (h : MeshCellCheck k L U Q upper) :
    (∫ v in ((k : ℝ)/20000)..(((k : ℝ)+1)/20000), vaalerFoldedIntegrand v) ≤
      (upper : ℝ)/candidateScale := by
  obtain ⟨hk,hkmax,ht,ht',htt,hv,hL,hU,hQ,hL0,hU1,hQ0,hden,hupper⟩ := h
  have hs : (0 : ℝ) < candidateScale := by exact_mod_cast candidateScale_pos
  have ha : (0 : ℝ) < (k : ℝ)/20000 :=
    div_pos (by exact_mod_cast (show 0 < k by omega)) (by norm_num)
  have hab : (k : ℝ)/20000 ≤ ((k : ℝ)+1)/20000 := by linarith
  have hb : ((k : ℝ)+1)/20000 ≤ (1/2 : ℝ) := by
    have hh : (k : ℝ) ≤ 9999 := by exact_mod_cast hkmax
    linarith
  have hbmem : ((k : ℝ)+1)/20000 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith
  have hJa := meshProfile_contains (by omega : 0 ≤ k) ht
  have hJb := meshProfile_contains (by omega : 0 ≤ k+1) ht'
  have hqb := meshRatio_contains (by omega : 0 < k+1) (by omega : k+1 < 20000) ht' htt hv
  simp only [Int.cast_add,Int.cast_one] at hJb hqb
  rw [vaalerJhatCore_deriv hbmem] at hqb
  have hlJ : (L : ℝ)/candidateScale ≤ vaalerJhatCore (((k : ℝ)+1)/20000) :=
    (scaled_le candidateScale_pos hL).trans hJb.1
  have hJu : vaalerJhatCore ((k : ℝ)/20000) ≤ (U : ℝ)/candidateScale :=
    hJa.2.trans (scaled_le candidateScale_pos hU)
  have hq : vaalerJhatSlope (((k : ℝ)+1)/20000)/(((k : ℝ)+1)/20000) ≤
      (Q : ℝ)/candidateScale := hqb.2.trans (scaled_le candidateScale_pos hQ)
  have hB : Contains candidateScale (meshV (k+1)) (((k : ℝ)+1)/20000) := by
    simpa only [Int.cast_add,Int.cast_one] using meshV_contains (k+1)
  have hcell := cellUpperEval_integral_bound candidateScale_pos ha hab hb
    (meshV_contains k) hB (exactScaled_contains _ L) (exactScaled_contains _ U)
    (exactScaled_contains _ Q) hden
    (div_nonneg (by exact_mod_cast hL0) hs.le) hlJ hJu
    ((div_le_one hs).mpr (by exact_mod_cast hU1))
    (le_rfl : vaalerJhatSlope ((k : ℝ)/20000)/((k : ℝ)/20000) ≤
      vaalerJhatSlope ((k : ℝ)/20000)/((k : ℝ)/20000)) hq
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hQ0) hs.le)
  exact hcell.trans (scaled_le candidateScale_pos hupper)

end TwinBrunSieve.Certificate45
