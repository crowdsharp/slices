/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0136_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0136_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0136-zarankiewicz-bipartite-turan`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0136-zarankiewicz-bipartite-turan/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- @donor: finite-pairwise-square-trace | The sum of pairwise squared differences is twice the unnormalized variance. -/
theorem crowdsharp_pairwise_square_trace (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  have h (i j : Fin n) : (x i - x j)^2 = (x i)^2 + (x j)^2 - (2 * x i) * x j := by ring1
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring1

example (x : Fin 8 → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) = 2 * (8 * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) :=
  crowdsharp_pairwise_square_trace 8 x
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0136-zarankiewicz-bipartite-turan`) feeding `summit-zarankiewicz-bipartite-turan` (Zarankiewicz K_{s,t}-Free Bipartite Graph Tightness Conjecture (z(n, n; s, s) = Θ_s(n^{2 − 1/s}))):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 14/5) -/
def w12_s0d_0136_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((14 : ℝ) / (5 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((28 : ℝ) / (5 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0136_spec := by
  intro n x
  rw [crowdsharp_pairwise_square_trace n x]
  ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
