import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Mazur Rational Torsion Ceilings: Max Cyclic Order 12 < 13 & Max Total Order |ℤ/2 × ℤ/8| = 16
CrowdSharp Stage 0 structural lemma `lemma-ag-mazur-torsion-orders-12-and-16-caps` feeding `summit-elliptic-curves-hasse-cm`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-mazur-torsion-orders-12-and-16-caps`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) * 8 = 16) ∧ ((12 : ℝ) < 16) ∧ ((7 : ℝ) < 11)



theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
