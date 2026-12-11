/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0447_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0447_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0447-w7-catalan-segner-convolution`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0447-w7-catalan-segner-convolution/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0447-w7-catalan-segner-convolution`) feeding `summit-w7-catalan-segner-convolution` (Catalan Growth Recurrence ((n + 2) C_{n+1} = 2 (2n + 1) C_n for All n ∈ ℕ)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 38/12) -/
def w12_s0d_0447_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((38 : ℝ) / (12 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((76 : ℝ) / (12 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0447_spec := by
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
