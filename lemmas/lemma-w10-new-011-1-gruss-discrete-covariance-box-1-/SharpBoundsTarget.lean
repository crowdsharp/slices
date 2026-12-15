import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_011_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_011_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-011-1-gruss-discrete-covariance-box-1-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-011-1-gruss-discrete-covariance-box-1- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-011-1-gruss-discrete-covariance-box-1-`) feeding `summit-w10-gruss-discrete-covariance-box-1-3` (Grüss All-n Discrete Covariance Theorem on Box [0, 1] × [0, 3]):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (15, 16)) -/
def w10_new_011_1_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((31 : ℝ)) * ((15 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (16 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((15 : ℝ) * u i + (16 : ℝ) * v i) ^ 2) =
      (240 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

theorem target_lemma : w10_new_011_1_spec := by
  intro d u v
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
