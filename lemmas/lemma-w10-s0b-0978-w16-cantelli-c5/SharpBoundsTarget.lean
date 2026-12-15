import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0978_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0978_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0978-w16-cantelli-c5`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0978-w16-cantelli-c5/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0978-w16-cantelli-c5`) feeding `summit-w16-cantelli-c5` (Scaled Cantelli Tail 1/(1 + 5k²) Positivity & Unit-Ceiling Summit):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (36, 2)) -/
def w10_s0b_0978_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((38 : ℝ)) * ((36 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((36 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) =
      (72 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

theorem target_lemma : w10_s0b_0978_spec := by
  intro d u v
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
