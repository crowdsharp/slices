import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Kantorovich–Fenchel Duality Inequality (φ(x) + φ*(y) ≥ x·y) (`lemma-w8-brenier-fenchel-young-dual`):
    Certifies the quadratic Legendre–Fenchel dual bound powering Kantorovich duality. -/
def lemma_w8_brenier_fenchel_young_dual_spec : Prop :=
  ∀ (x y : ℝ), x * y ≤ x ^ 2 / 2 + y ^ 2 / 2

theorem target_lemma : lemma_w8_brenier_fenchel_young_dual_spec := by
  intro x y
  nlinarith only [sq_nonneg (x-y)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
