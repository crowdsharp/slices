/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_qm_am_variance_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_qm_am_variance_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-qm-am-variance-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-qm-am-variance-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Lagrange Variance Identity (∑_{i,j} (x_i − x_j)² = 2 n ∑ x_i² − 2 (∑ x_i)²) (`lemma-w6-qm-am-variance-identity`):
    Expresses the QM-AM gap explicitly as a sum of squares of pairwise differences. -/
def lemma_w6_qm_am_variance_identity_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      2 * (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - 2 * (∑ i : Fin n, x i) ^ 2



theorem target_lemma : lemma_w6_qm_am_variance_identity_spec  := by
  intro n x
  have h (i : Fin n) :
      (∑ j : Fin n, (x i - x j) ^ 2) =
        (n : ℝ) * (x i) ^ 2 - (2 * x i) * (∑ j : Fin n, x j) + (∑ j : Fin n, (x j) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
