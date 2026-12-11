/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0015_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0015_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0015-mirsky-poset-antichain-duality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0015-mirsky-poset-antichain-duality/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0015-mirsky-poset-antichain-duality`) feeding `summit-mirsky-poset-antichain-duality` (Mirsky's Poset Chain-Antichain Duality & Erdős–Szekeres Monotone Subsequence Theorem):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 16/2) -/
def w12_s0d_0015_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((16 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((32 : ℝ) / (2 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0015_spec := by
  intro n x
  have hrow (i : Fin n) :
      (∑ j, (x i - x j) ^ 2) =
        (n : ℝ) * x i ^ 2 - (2 * x i) * (∑ j, x j) + ∑ j, x j ^ 2 := by
    calc
      _ = ∑ j : Fin n, (x i ^ 2 - (2 * x i) * x j + x j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
