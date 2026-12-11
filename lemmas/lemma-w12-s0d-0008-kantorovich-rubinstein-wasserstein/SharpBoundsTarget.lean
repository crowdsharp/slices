/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0008_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0008_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0008-kantorovich-rubinstein-wasserstein`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0008-kantorovich-rubinstein-wasserstein/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0008-kantorovich-rubinstein-wasserstein`) feeding `summit-kantorovich-rubinstein-wasserstein` (Kantorovich–Rubinstein Wasserstein-1 Duality & Metric Total-Variation Coupling):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (9, 2)) -/
def w12_s0d_0008_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((9 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((9 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) =
      (162 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (8 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0008_spec := by
  intro n u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
