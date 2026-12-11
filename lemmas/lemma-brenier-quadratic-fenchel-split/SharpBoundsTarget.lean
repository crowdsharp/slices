import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Brenier Potential Splitting Identity (½(x − y)² = ½x² + ½y² − x y) (`lemma-brenier-quadratic-fenchel-split`):
    Converts quadratic Wasserstein-2 cost into the Legendre–Fenchel maximization of ⟨x, y⟩ over convex potentials. -/
def lemma_brenier_quadratic_fenchel_split_spec : Prop :=
  ∀ (x y : ℝ), (x - y) ^ 2 / 2 = x ^ 2 / 2 + y ^ 2 / 2 - x * y

theorem target_lemma : lemma_brenier_quadratic_fenchel_split_spec := by
  intro x y
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
