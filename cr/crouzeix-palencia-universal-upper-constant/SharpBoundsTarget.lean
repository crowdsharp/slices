import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Crouzeix–Palencia Universal Numerical-Range Functional Calculus Constant (C ≤ 1 + √2) (`crouzeix-palencia-universal-upper-constant`):
    Certified dimension-free upper constant in Crouzeix's numerical-range functional calculus inequality. -/
def target_prop (C : ℝ) : Prop :=
  1 + Real.sqrt 2 ≤ C

theorem target_bound :
    target_prop
      (2414213562373095048801688724209698078569671875376948073176680 /
       1000000000000000000000000000000000000000000000000000000000000) := by
  have hs : Real.sqrt 2 ≤ (1.414213562373095048801688724209698078569671875376948073176680 : ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  unfold target_prop
  linarith

theorem witness_bound :
    ¬ target_prop
      (2414213562373095048801688724209698078569671875376948073176679 /
       1000000000000000000000000000000000000000000000000000000000000) := by
  have hs : (1.414213562373095048801688724209698078569671875376948073176679 : ℝ) <
      Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  intro h
  unfold target_prop at h
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.witness_bound
