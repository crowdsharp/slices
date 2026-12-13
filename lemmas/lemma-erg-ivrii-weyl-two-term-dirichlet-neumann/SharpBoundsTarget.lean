/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-ivrii-weyl-two-term-dirichlet-neumann`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-ivrii-weyl-two-term-dirichlet-neumann/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ivrii Conjecture Implies Hermann Weyl's Two-Term Boundary-Area Asymptotic (±(1/4) ω_{d−1} |∂Ω| Opposite Signs for Neumann vs. Dirichlet!)
CrowdSharp Stage 0 structural lemma `lemma-erg-ivrii-weyl-two-term-dirichlet-neumann` feeding `summit-ivrii-periodic-billiard-orbits`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-ivrii-weyl-two-term-dirichlet-neumann`. -/
def lemma_statement : Prop :=
  ∀ main bnd : ℝ, 0 < bnd → (main - (1 : ℝ) / 4 * bnd) < (main + (1 : ℝ) / 4 * bnd) ∧ (((main + (1 : ℝ) / 4 * bnd) + (main - (1 : ℝ) / 4 * bnd)) / 2 = main)

theorem target_lemma : lemma_statement := by
  intro main bnd hbnd
  constructor <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
