import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Critical Sobolev Conjugate Exponent 2* = 2n / (n − 2) Equals 6 in Dimension n = 3 (1/2 − 1/3 = 1/6)
CrowdSharp Stage 0 structural lemma `lemma-geom-sobolev-critical-exponent-2star-dim3` feeding `summit-sobolev-hardy-log-sobolev`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-sobolev-critical-exponent-2star-dim3`. -/
def lemma_statement : Prop :=
  ((2 * (3 : ℝ)) / (3 - 2) = 6) ∧ ((1 : ℝ) / 2 - (1 : ℝ) / 3 = (1 : ℝ) / 6)

theorem target_lemma : lemma_statement := by

  norm_num [lemma_statement]


end SharpBounds

#print axioms SharpBounds.target_lemma
