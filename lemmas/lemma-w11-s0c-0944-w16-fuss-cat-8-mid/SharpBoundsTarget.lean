import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0944_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0944_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0944-w16-fuss-cat-8-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0944-w16-fuss-cat-8-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0944-w16-fuss-cat-8-mid`) feeding `summit-w16-fuss-cat-8-mid` (8-ary Fuss–Catalan Mid-Scale Envelope Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 42, Offset 23) -/
def w11_s0c_0944_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((42 : ℝ) * M i j + (23 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((42 : ℝ) * M i j + (23 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0944_spec := by
  intro rows cols M
  let v (p : Fin rows × Fin cols) : ℝ := 42 * M p.1 p.2 + 23
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin rows × Fin cols => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one] at h
  simpa only [← Finset.univ_product_univ, Finset.sum_product, v] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
