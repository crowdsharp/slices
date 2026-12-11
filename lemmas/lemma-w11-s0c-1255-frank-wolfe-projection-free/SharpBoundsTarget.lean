/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1255_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1255_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1255-frank-wolfe-projection-free`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1255-frank-wolfe-projection-free/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1255-frank-wolfe-projection-free`) feeding `summit-frank-wolfe-projection-free` (Frank–Wolfe O(2 C_f / (k + 2)) Projection-Free Convex Convergence):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 9, Coupling 2) -/
def w11_s0c_1255_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (9 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((4 : ℝ) / (36 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_s0c_1255_spec := by
  intro n u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  nlinarith only [sq_nonneg (3*u i+v i/3)]

#print axioms target_lemma

end CrowdSharp.Lemmas
