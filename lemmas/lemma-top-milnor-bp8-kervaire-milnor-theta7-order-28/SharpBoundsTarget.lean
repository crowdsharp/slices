/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-milnor-bp8-kervaire-milnor-theta7-order-28`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-milnor-bp8-kervaire-milnor-theta7-order-28/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kervaire–Milnor Exact Formula for |bP₈| = |Θ₇| = 2^{3} · (2⁴ − 1) · B₂ · 4 / 2 = 8 · 15 · (1/6) · 2 / ... = 2 · 2² · (2³ − 1) = 4 · 7 = 28 Exotic 7-Spheres!
CrowdSharp Stage 0 structural lemma `lemma-top-milnor-bp8-kervaire-milnor-theta7-order-28` feeding `summit-bott-adams-exotic-spheres`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-milnor-bp8-kervaire-milnor-theta7-order-28`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) ^ 2 * (2 ^ 3 - 1) = 28) ∧ ((2 : ℝ) ^ 6 * (2 ^ 5 - 1) / 2 = 992)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
