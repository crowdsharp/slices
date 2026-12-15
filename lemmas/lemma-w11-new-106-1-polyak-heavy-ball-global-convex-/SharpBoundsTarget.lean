import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_106_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_106_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-106-1-polyak-heavy-ball-global-convex-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-106-1-polyak-heavy-ball-global-convex- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-106-1-polyak-heavy-ball-global-convex-`) feeding `summit-w11-polyak-heavy-ball-global-convex-counterexample-frontier` (Global Non-Quadratic Heavy-Ball Stability Region & Triple-Momentum Frontier):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 25, Coupling 17) -/
def w11_new_106_1_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (25 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (17 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((289 : ℝ) / (100 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_new_106_1_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  nlinarith only [sq_nonneg (u i + (17/50 : ℝ)*v i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
