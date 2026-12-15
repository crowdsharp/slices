import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_125_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_125_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-125-2-causal-inference-semiparametric-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-125-2-causal-inference-semiparametric- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-125-2-causal-inference-semiparametric-`) feeding `summit-w11-causal-inference-semiparametric-neymann-orthog-frontier` (Double/Debiased Machine Learning Finite-Sample Remainder Constant Frontier):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 40, Coupling 18) -/
def w11_new_125_2_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (40 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (18 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((324 : ℝ) / (160 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_new_125_2_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  nlinarith only [sq_nonneg (80 * u i + 18 * v i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
