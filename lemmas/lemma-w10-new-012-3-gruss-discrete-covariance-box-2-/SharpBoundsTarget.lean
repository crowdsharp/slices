import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_012_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_012_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-012-3-gruss-discrete-covariance-box-2-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-012-3-gruss-discrete-covariance-box-2- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-012-3-gruss-discrete-covariance-box-2-`) feeding `summit-w10-gruss-discrete-covariance-box-2-4` (Grüss All-n Discrete Covariance Theorem on Box [0, 2] × [0, 4]):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (20, 16)) -/
def w10_new_012_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((36 : ℝ)) * ((20 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (16 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((20 : ℝ) * u i + (16 : ℝ) * v i) ^ 2) =
      (320 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

theorem target_lemma : w10_new_012_3_spec := by
  intro d u v
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
