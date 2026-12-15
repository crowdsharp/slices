/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0239_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0239_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0239-approx-online-algorithms`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0239-approx-online-algorithms/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0239-approx-online-algorithms`) feeding `summit-approx-online-algorithms` (Approximation & Online Algorithms Summit (Submodular 1-1/e, Christofides 3/2 & Graham)):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 25, Coupling 7) -/
def w11_s0c_0239_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (25 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (7 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((49 : ℝ) / (100 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_s0c_0239_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have h : (25 : ℝ) * u i ^ 2 + 7 * (u i * v i) + 49 / 100 * v i ^ 2 =
      (5 * u i + (7 / 10) * v i) ^ 2 := by ring
  rw [h]
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
