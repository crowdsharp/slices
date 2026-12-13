import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0461_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0461_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0461-w12-apery-zeta2-numbers`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0461-w12-apery-zeta2-numbers/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0461-w12-apery-zeta2-numbers`) feeding `summit-w12-apery-zeta2-numbers` (Apéry ζ(2) Irrationality Sequence a_n = ∑ C(n,k)² C(n+k,k) Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 18, Multiplier m = 14) -/
def w9_s0_0461_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((18 : ℝ) * d i + (14 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((18 : ℝ) * d i + (14 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0461_spec := by
  intro n d
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => 18 * d i + 14)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
