import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_127_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_127_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-127-3-distributed-consensus-byzantine-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-127-3-distributed-consensus-byzantine- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-127-3-distributed-consensus-byzantine-`) feeding `summit-w11-distributed-consensus-byzantine-gradient-coding-frontier` (Byzantine-Resilient Distributed Optimization Breakdown & Bias Constant Frontier):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 4, Coupling 19) -/
def w11_new_127_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (4 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (19 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((361 : ℝ) / (16 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_new_127_3_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  nlinarith only [sq_nonneg (8 * u i + 19 * v i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
