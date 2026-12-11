/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0123_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0123_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0123-tverberg-radon-convex-hull-partition`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0123-tverberg-radon-convex-hull-partition/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0123-tverberg-radon-convex-hull-partition`) feeding `summit-tverberg-radon-convex-hull-partition` (Tverberg's (r − 1)(d + 1) + 1 Intersecting Convex-Hull Partition & Radon's d + 2 Theorem):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (42, 4)) -/
def w12_s0d_0123_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((42 : ℝ) * u i + (4 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((42 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) =
      (3528 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (32 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0123_spec := by
  intro n u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
