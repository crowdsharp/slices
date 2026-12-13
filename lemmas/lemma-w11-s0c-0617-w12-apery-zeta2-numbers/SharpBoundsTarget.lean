import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0617_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0617_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0617-w12-apery-zeta2-numbers`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0617-w12-apery-zeta2-numbers/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0617-w12-apery-zeta2-numbers`) feeding `summit-w12-apery-zeta2-numbers` (Apéry ζ(2) Irrationality Sequence a_n = ∑ C(n,k)² C(n+k,k) Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 16, Offset 16) -/
def w11_s0c_0617_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((16 : ℝ) * M i j + (16 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((16 : ℝ) * M i j + (16 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0617_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r × Fin c => (1 : ℝ))
    (fun ij => 16 * M ij.1 ij.2 + 16)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
