/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-smooth-gd-descent-step-1-over-l`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-smooth-gd-descent-step-1-over-l/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact L-Smooth Gradient Descent Step η = 1/L Energy Drop (f(x − (1/L)∇f) ≤ f(x) − (1/L)‖∇f‖² + (L/2)(1/L)²‖∇f‖² = f(x) − (1/(2L))‖∇f‖²!)
CrowdSharp Stage 0 structural lemma `lemma-opt-smooth-gd-descent-step-1-over-l` feeding `summit-convex-optimization-rates`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-smooth-gd-descent-step-1-over-l`. -/
def lemma_statement : Prop :=
  ∀ fx g2 L : ℝ, 0 < L → fx - (1 / L) * g2 + (L / 2) * (1 / L) ^ 2 * g2 = fx - g2 / (2 * L)

theorem target_lemma : lemma_statement := by
  intro fx g2 L hL
  field_simp
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
