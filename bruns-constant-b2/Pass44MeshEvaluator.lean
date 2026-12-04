import Pass44TrigIntervals
import Pass43ProfileEvaluator

namespace TwinBrunSieve.Certificate44
open Certificate43

def meshV (k : ℤ) : Box := fracPos candidateScale k 20000

def meshAngle (k : ℤ) : Box := mul candidateScale candidatePi (meshV k)

def meshSin (k : ℤ) : Box := sinEval15 candidateScale (meshAngle k)

def meshCos (k : ℤ) : Box := cosEval15 candidateScale (meshAngle k)

def meshProfile (k : ℤ) : Box :=
  profileEval candidateScale candidatePi (meshV k) (meshSin k) (meshCos k)

def meshRatio (k : ℤ) : Box :=
  ratioEval candidateScale candidatePi (meshV k) (meshSin k) (meshCos k)

theorem meshV_contains (k : ℤ) : Contains candidateScale (meshV k) ((k : ℝ)/20000) :=
  gridPoint_contains k

theorem meshAngle_contains (k : ℤ) :
    Contains candidateScale (meshAngle k) (Real.pi*((k : ℝ)/20000)) :=
  mul_contains candidateScale_pos candidatePi_contains (meshV_contains k)

/-- The transcendental inputs are now justified uniformly over the nonnegative mesh. -/
theorem meshTrig_contains {k : ℤ} (hk : 0 ≤ k) :
    Contains candidateScale (meshSin k) (Real.sin (Real.pi*((k : ℝ)/20000))) ∧
    Contains candidateScale (meshCos k) (Real.cos (Real.pi*((k : ℝ)/20000))) := by
  have hx : 0 ≤ Real.pi*((k : ℝ)/20000) :=
    mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast hk) (by norm_num))
  exact ⟨sinEval15_contains candidateScale_pos (meshAngle_contains k) hx,
    cosEval15_contains candidateScale_pos (meshAngle_contains k) hx⟩

/-- Only a finite rounded-denominator check remains for each concrete profile box. -/
theorem meshProfile_contains {k : ℤ} (hk : 0 ≤ k) (ht : 0 < (meshSin k).lo) :
    Contains candidateScale (meshProfile k) (vaalerJhatCore ((k : ℝ)/20000)) :=
  profileEval_contains candidateScale_pos candidatePi_contains (meshV_contains k)
    (meshTrig_contains hk).1 (meshTrig_contains hk).2 ht

/-- The mesh evaluator encloses the actual derivative ratio, with all finite premises explicit. -/
theorem meshRatio_contains {k : ℤ} (hk : 0 < k) (hk' : k < 20000)
    (ht : 0 < (meshSin k).lo)
    (ht2 : 0 < (mul candidateScale (meshSin k) (meshSin k)).lo)
    (hv : 0 < (meshV k).lo) :
    Contains candidateScale (meshRatio k)
      (deriv vaalerJhatCore ((k : ℝ)/20000) / ((k : ℝ)/20000)) := by
  have hmem : (k : ℝ)/20000 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by exact_mod_cast hk) (by norm_num)
    · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 20000)]
      norm_num
      exact_mod_cast hk'
  exact ratioEval_actual_deriv candidateScale_pos hmem candidatePi_contains (meshV_contains k)
    (meshTrig_contains hk.le).1 (meshTrig_contains hk.le).2 ht ht2 hv

end TwinBrunSieve.Certificate44
