/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0433_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0433_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0433-w7-binomial-weighted-sum-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0433-w7-binomial-weighted-sum-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0433-w7-binomial-weighted-sum-identity`) feeding `summit-w7-binomial-weighted-sum-identity` (Weighted Binomial Sum Identity (∑_{k=0}^n k C(n, k) = n · 2^{n−1})):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 24/12) -/
def w12_s0d_0433_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((24 : ℝ) / (12 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((48 : ℝ) / (12 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0433_spec := by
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
