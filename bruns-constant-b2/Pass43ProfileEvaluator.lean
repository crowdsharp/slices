import Pass43ScaledIntervals

namespace TwinBrunSieve.Certificate43

/-- These integer operations follow the candidate generator's profile formula. -/
def profileEval (S : ℤ) (P V T C : Box) : Box :=
  add (mul S (mul S (mul S P V) (sub (point S 1) V)) (divide S C T)) V

def slopeEval (S : ℤ) (P V T C : Box) : Box :=
  sub (add (point S 1)
    (mul S (mul S P (sub (point S 1) (mul S (point S 2) V))) (divide S C T)))
    (divide S (mul S (mul S (mul S P P) V) (sub (point S 1) V)) (mul S T T))

def ratioEval (S : ℤ) (P V T C : Box) : Box := divide S (slopeEval S P V T C) V

/-- Correct sine and cosine input boxes suffice to enclose the actual profile. -/
theorem profileEval_contains {S : ℤ} (hS : 0 < S) {P V T C : Box} {v : ℝ}
    (hP : Contains S P Real.pi) (hV : Contains S V v)
    (hT : Contains S T (Real.sin (Real.pi*v)))
    (hC : Contains S C (Real.cos (Real.pi*v))) (hTpos : 0 < T.lo) :
    Contains S (profileEval S P V T C) (vaalerJhatCore v) := by
  have h1 := point_contains hS 1
  have h := add_contains
    (mul_contains hS (mul_contains hS (mul_contains hS hP hV) (sub_contains h1 hV))
      (divide_contains hS hC hT (Or.inl hTpos))) hV
  simpa only [Int.cast_one,vaalerJhatCore] using h

/-- Squared-sine positivity is an explicit finite check, not inferred from rounding. -/
theorem slopeEval_contains {S : ℤ} (hS : 0 < S) {P V T C : Box} {v : ℝ}
    (hP : Contains S P Real.pi) (hV : Contains S V v)
    (hT : Contains S T (Real.sin (Real.pi*v)))
    (hC : Contains S C (Real.cos (Real.pi*v)))
    (hTpos : 0 < T.lo) (hTTpos : 0 < (mul S T T).lo) :
    Contains S (slopeEval S P V T C) (vaalerJhatSlope v) := by
  have h1 := point_contains hS 1
  have h2 := point_contains hS 2
  have h := sub_contains
    (add_contains h1 (mul_contains hS
      (mul_contains hS hP (sub_contains h1 (mul_contains hS h2 hV)))
      (divide_contains hS hC hT (Or.inl hTpos))))
    (divide_contains hS
      (mul_contains hS (mul_contains hS (mul_contains hS hP hP) hV) (sub_contains h1 hV))
      (mul_contains hS hT hT) (Or.inl hTTpos))
  simpa only [Int.cast_one,Int.cast_ofNat,vaalerJhatSlope,pow_two] using h

theorem ratioEval_contains {S : ℤ} (hS : 0 < S) {P V T C : Box} {v : ℝ}
    (hP : Contains S P Real.pi) (hV : Contains S V v)
    (hT : Contains S T (Real.sin (Real.pi*v)))
    (hC : Contains S C (Real.cos (Real.pi*v)))
    (hTpos : 0 < T.lo) (hTTpos : 0 < (mul S T T).lo) (hVpos : 0 < V.lo) :
    Contains S (ratioEval S P V T C) (vaalerJhatSlope v/v) :=
  divide_contains hS (slopeEval_contains hS hP hV hT hC hTpos hTTpos) hV (Or.inl hVpos)

/-- The same enclosure holds for Lean's actual derivative in the profile interior. -/
theorem ratioEval_actual_deriv {S : ℤ} (hS : 0 < S) {P V T C : Box} {v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hP : Contains S P Real.pi) (hV : Contains S V v)
    (hT : Contains S T (Real.sin (Real.pi*v)))
    (hC : Contains S C (Real.cos (Real.pi*v)))
    (hTpos : 0 < T.lo) (hTTpos : 0 < (mul S T T).lo) (hVpos : 0 < V.lo) :
    Contains S (ratioEval S P V T C) (deriv vaalerJhatCore v/v) := by
  rw [vaalerJhatCore_deriv hv]
  exact ratioEval_contains hS hP hV hT hC hTpos hTTpos hVpos

def candidateScale : ℤ := 10^18
/-- These are the exact stored endpoints from the retained reference generator. -/
def candidatePi : Box := ⟨3141592653589792980,3141592653589793504⟩

theorem candidateScale_pos : 0 < candidateScale := by norm_num [candidateScale]

/-- Mathlib's established pi bounds certify the stored interval directly. -/
theorem candidatePi_contains : Contains candidateScale candidatePi Real.pi := by
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  norm_num [Contains,candidateScale,candidatePi]
  constructor <;> linarith

theorem gridPoint_contains (k : ℤ) :
    Contains candidateScale (fracPos candidateScale k 20000) ((k : ℝ)/20000) :=
  fracPos_contains candidateScale_pos (by norm_num) k

end TwinBrunSieve.Certificate43
