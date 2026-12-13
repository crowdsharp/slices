import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0838_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0838_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0838-w2-kneser-lovasz-chromatic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0838-w2-kneser-lovasz-chromatic/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0838-w2-kneser-lovasz-chromatic`) feeding `summit-w2-kneser-lovasz-chromatic` (Kneser Graphs KG(n, k): Lovász Chromatic Number n - 2k + 2 Summit):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 19/22) -/
def w12_s0d_0838_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((19 : ℝ) / (22 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((38 : ℝ) / (22 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0838_spec := by
  intro n x
  have h (a b : ℝ) : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ i : Fin n, (n : ℝ) * x i ^ 2) = (n : ℝ) * ∑ i : Fin n, x i ^ 2 by
        rw [Finset.mul_sum]]
  have heq : (∑ i : Fin n, 2 * x i * (∑ j : Fin n, x j)) =
      2 * (∑ j : Fin n, x j) * (∑ i : Fin n, x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
