import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0173_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0173_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0173-kelly-markowitz-risk-measures`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0173-kelly-markowitz-risk-measures/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0173-kelly-markowitz-risk-measures`) feeding `summit-kelly-markowitz-risk-measures` (Kelly Growth, Markowitz, Merton Portfolio & Risk Measures Summit):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (26, 6)) -/
def w9_s0_0173_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((26 : ℝ) * u i + (6 : ℝ) * v i) ^ 2 + ((26 : ℝ) * u i - (6 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((676 : ℝ) * (u i) ^ 2 + (36 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0173_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
