import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Smooth 4-Manifold Genus Formulas: Degree-5 Quintic in ℂℙ² ((5−1)(5−2)/2 = 6) & Torus Knot T(3,5) Slice Genus ((3−1)(5−1)/2 = 4)
CrowdSharp Stage 0 structural lemma `lemma-top-kronheimer-mrowka-rasmussen-genus-identities` feeding `summit-algebraic-topology-homotopy-ktheory-cobordism-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-kronheimer-mrowka-rasmussen-genus-identities`. -/
def lemma_statement : Prop :=
  ((((5 : ℝ) - 1) * (5 - 2)) / 2 = 6) ∧ ((((3 : ℝ) - 1) * (5 - 1)) / 2 = 4)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
