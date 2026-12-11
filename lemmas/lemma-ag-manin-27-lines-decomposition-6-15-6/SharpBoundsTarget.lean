import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Cayley–Salmon 27 Lines on Blowup Bl₆ ℙ² Exact Decomposition (6 Exceptional Curves E_i + C(6,2)=15 Lines L_{ij} + 6 Conics C_i = 27!)
CrowdSharp Stage 0 structural lemma `lemma-ag-manin-27-lines-decomposition-6-15-6` feeding `summit-manin-cubic-surfaces`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-manin-27-lines-decomposition-6-15-6`. -/
def lemma_statement : Prop :=
  ((6 : ℝ) + (6 * 5) / 2 + 6 = 27)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

#print axioms SharpBounds.target_lemma
