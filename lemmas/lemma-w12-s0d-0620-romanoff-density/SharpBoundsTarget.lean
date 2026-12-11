/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0620_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0620_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0620-romanoff-density`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0620-romanoff-density/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0620-romanoff-density`) feeding `summit-romanoff-density` (Romanoff's Theorem & Exact Density of p + 2^k):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (6, 17)) -/
def w12_s0d_0620_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((6 : ℝ) * u i + (17 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((6 : ℝ) * u i - (17 : ℝ) * v i) ^ 2) =
      (72 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (578 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0620_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
