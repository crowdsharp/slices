/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0236_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0236_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0236-convex-optimization-rates`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0236-convex-optimization-rates/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0236-convex-optimization-rates`) feeding `summit-convex-optimization-rates` (First-Order Convex Optimization Summit (Smooth GD, PL, Fenchel & LSE)):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 22, Coupling 7) -/
def w11_s0c_0236_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (22 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (7 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((49 : ℝ) / (88 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_s0c_0236_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) (sq_nonneg (u i + (7/44 : ℝ)*v i))
  nlinarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
