/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-adams-j-homomorphism-bernoulli-pi3-pi7`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-adams-j-homomorphism-bernoulli-pi3-pi7/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adams J-Homomorphism Image Orders in Stable Stems (denom(B₂ / 4) = denom((1/6)/4) = 24 = |π₃^s|; denom(B₄ / 8) = denom((1/30)/8) = 240 = |π₇^s|!)
CrowdSharp Stage 0 structural lemma `lemma-top-adams-j-homomorphism-bernoulli-pi3-pi7` feeding `summit-homotopy-spheres-stable-stems`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-adams-j-homomorphism-bernoulli-pi3-pi7`. -/
def lemma_statement : Prop :=
  (((1 : ℝ) / 6) / 4 = 1 / 24) ∧ (((1 : ℝ) / 30) / 8 = 1 / 240)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
