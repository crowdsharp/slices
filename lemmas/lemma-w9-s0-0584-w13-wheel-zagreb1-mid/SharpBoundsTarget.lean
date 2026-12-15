import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0584_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0584_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0584-w13-wheel-zagreb1-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0584-w13-wheel-zagreb1-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0584-w13-wheel-zagreb1-mid`) feeding `summit-w13-wheel-zagreb1-mid` (Wheel Graph W_n First Zagreb Index M₁(W_n) Mid-Scale Envelope Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 30, Multiplier m = 17) -/
def w9_s0_0584_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((30 : ℝ) * d i + (17 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((30 : ℝ) * d i + (17 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0584_spec := by
  intro n d
  simpa only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => (30 : ℝ) * d i + 17)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
