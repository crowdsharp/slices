import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0546_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0546_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0546-w13-harm-h3-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0546-w13-harm-h3-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0546-w13-harm-h3-asymp`) feeding `summit-w13-harm-h3-asymp` (Harmonic Numbers H_n^(3) Asymptotic Horizon Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 29, Multiplier m = 16) -/
def w9_s0_0546_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((29 : ℝ) * d i + (16 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((29 : ℝ) * d i + (16 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0546_spec := by
  intro n d
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => 29 * d i + 16)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
