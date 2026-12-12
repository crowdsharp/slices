import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Hasse–Weil Elliptic Point-Count Window |#E(𝔽_q) − (q + 1)| ≤ 2√q Certified at q = 5 (≤ 4) and q = 7 (≤ 5)
CrowdSharp Stage 0 structural lemma `lemma-ag-hasse-weil-f5-f7-interval-width` feeding `summit-elliptic-curves-hasse-cm`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-hasse-weil-f5-f7-interval-width`. -/
def lemma_statement : Prop :=
  ((4 : ℝ) ^ 2 < 4 * 5 ∧ 4 * 5 < (5 : ℝ) ^ 2) ∧ ((5 : ℝ) ^ 2 < 4 * 7 ∧ 4 * 7 < (6 : ℝ) ^ 2)



theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
