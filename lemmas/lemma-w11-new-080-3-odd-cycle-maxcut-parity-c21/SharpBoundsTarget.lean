import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_080_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_080_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-080-3-odd-cycle-maxcut-parity-c21`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-080-3-odd-cycle-maxcut-parity-c21/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-080-3-odd-cycle-maxcut-parity-c21`) feeding `summit-w11-odd-cycle-maxcut-parity-c21` (Odd-Cycle Max-Cut Parity Obstruction Theorem on C_21 (Max Cut = 20/21)):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 35, Offset 15) -/
def w11_new_080_3_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((35 : ℝ) * M i j + (15 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((35 : ℝ) * M i j + (15 : ℝ)) ^ 2)

theorem target_lemma : w11_new_080_3_spec := by
  intro rows cols M
  let v (p : Fin rows × Fin cols) : ℝ := 35 * M p.1 p.2 + 15
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin rows × Fin cols => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one] at h
  simpa only [← Finset.univ_product_univ, Finset.sum_product, v] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
