/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_projection_obtuse_contraction/ -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Euclidean Variational Projection Pythagorean Contraction (`lemma-projection-obtuse-contraction`): Proves the strengthened Pythagorean contraction of convex Euclidean projection from the first-order obtuse-angle variational inequality. -/
def lemma_projection_obtuse_contraction_spec : Prop :=
  ∀ (d : ℕ) (z y x_star : Fin d → ℝ),
    (∑ j : Fin d, (y j - z j) * (y j - x_star j) ≤ 0) →
    (∑ j : Fin d, (y j - x_star j) ^ 2) + (∑ j : Fin d, (y j - z j) ^ 2) ≤
    (∑ j : Fin d, (z j - x_star j) ^ 2)

theorem target_lemma : lemma_projection_obtuse_contraction_spec := by
  intro d z y x_star h
  have he : (∑ j : Fin d, (z j - x_star j)^2) =
      (∑ j : Fin d, (y j - x_star j)^2) + (∑ j : Fin d, (y j - z j)^2) -
        2 * (∑ j : Fin d, (y j - z j) * (y j - x_star j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  linarith only [h, he]

#print axioms target_lemma

end CrowdSharp.Lemmas
