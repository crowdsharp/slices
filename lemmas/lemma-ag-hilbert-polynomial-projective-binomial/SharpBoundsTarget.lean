import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Hilbert Function of Degree-d Hypersurfaces in ℙ² & ℙ³: C(2+2, 2) = 6 Quadrics in ℙ² and C(3+3, 3) = 20 Cubics in ℙ³
CrowdSharp Stage 0 structural lemma `lemma-ag-hilbert-polynomial-projective-binomial` feeding `summit-hilbert-syzygy-koszul`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-hilbert-polynomial-projective-binomial`. -/
def lemma_statement : Prop :=
  (((4 : ℝ) * 3) / 2 = 6) ∧ (((6 : ℝ) * 5 * 4) / 6 = 20)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

#print axioms SharpBounds.target_lemma
