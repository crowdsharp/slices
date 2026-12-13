import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0981_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0981_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0981-w16-moment-tail-k3-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0981-w16-moment-tail-k3-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0981-w16-moment-tail-k3-mid`) feeding `summit-w16-moment-tail-k3-mid` (Third-Moment Concentration Tail 1/(1 + k³) Mid-Scale Envelope Summit):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (39, 2)) -/
def w10_s0b_0981_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((41 : ℝ)) * ((39 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((39 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) =
      (78 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

theorem target_lemma : w10_s0b_0981_spec := by
  intro d u v
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
