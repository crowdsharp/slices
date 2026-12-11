import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Hilbert Syzygy Global Dimension n & Koszul Binomial Alternating Euler Sum (1 − 3 + 3 − 1 = 0 in k[x, y, z], gl.dim = 3)
CrowdSharp Stage 0 structural lemma `lemma-ag-hilbert-syzygy-koszul-alternating-sum` feeding `summit-hilbert-syzygy-koszul`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-hilbert-syzygy-koszul-alternating-sum`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) - 3 + 3 - 1 = 0) ∧ ((1 : ℝ) - 4 + 6 - 4 + 1 = 0)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

#print axioms SharpBounds.target_lemma
