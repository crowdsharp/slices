/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-logistic-r4-chebyshev-conjugacy-period3`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-logistic-r4-chebyshev-conjugacy-period3/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ulam–von Neumann Chaotic Logistic Map r = 4 Quadratic Invariant (4 x (1 − x) ∈ [0, 1] Peaks at 1 at x = 1/2)
CrowdSharp Stage 0 structural lemma `lemma-erg-logistic-r4-chebyshev-conjugacy-period3` feeding `summit-chaos-sharkovskii-feigenbaum`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-logistic-r4-chebyshev-conjugacy-period3`. -/
def lemma_statement : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ 4 * x * (1 - x) ∧ 4 * x * (1 - x) ≤ 1 ∧ (1 - 4 * x * (1 - x) = (2 * x - 1) ^ 2)

theorem target_lemma : lemma_statement := by
  intro x hx h₁
  refine ⟨by positivity, ?_, by ring⟩
  nlinarith only [sq_nonneg (2*x-1)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
