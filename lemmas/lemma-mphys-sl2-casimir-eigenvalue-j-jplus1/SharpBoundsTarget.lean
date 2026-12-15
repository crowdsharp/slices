import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Quantum Angular Momentum SU(2)/sl₂ Casimir Eigenvalue j(j + 1) & Multiplet Dimension 2j + 1 (j = 1/2 ⇒ 3/4, dim 2; j = 1 AKLT ⇒ 2, dim 3!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-sl2-casimir-eigenvalue-j-jplus1` feeding `summit-lie-algebra-jacobi-sl2`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-sl2-casimir-eigenvalue-j-jplus1`. -/
def lemma_statement : Prop :=
  ((((1 : ℝ) / 2) * (1 / 2 + 1) = (3 : ℝ) / 4) ∧ (2 * ((1 : ℝ) / 2) + 1 = 2)) ∧ (((1 : ℝ) * (1 + 1) = 2) ∧ (2 * (1 : ℝ) + 1 = 3))

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

#print axioms SharpBounds.target_lemma
