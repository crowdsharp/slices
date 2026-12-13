import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0939_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0939_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0939-w16-knn-zagreb2-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0939-w16-knn-zagreb2-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0939-w16-knn-zagreb2-asymp`) feeding `summit-w16-knn-zagreb2-asymp` (Complete Bipartite K_{n,n} Second Zagreb M₂(K_{n,n}) Asymptotic Horizon Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 15, Multiplier m = 8) -/
def w9_s0_0939_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((15 : ℝ) * d i + (8 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((15 : ℝ) * d i + (8 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0939_spec := by
  intro n d
  simpa only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => (15 : ℝ) * d i + 8)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
