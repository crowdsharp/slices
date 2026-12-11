import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Midpoint Log-Concavity of the Standard Gaussian exp(−x²/2) (`lemma-w7-pl-midpoint-convex-exp`):
    Certifies that the standard Gaussian satisfies the Prékopa–Leindler hypothesis with equality on the diagonal. -/
def lemma_w7_pl_midpoint_convex_exp_spec : Prop :=
  ∀ (x y : ℝ), ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2

theorem target_lemma : lemma_w7_pl_midpoint_convex_exp_spec := by
  intro x y
  nlinarith only [sq_nonneg (x - y)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
