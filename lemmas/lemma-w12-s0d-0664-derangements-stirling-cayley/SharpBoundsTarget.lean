import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0664_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0664_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0664-derangements-stirling-cayley`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0664-derangements-stirling-cayley/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0664-derangements-stirling-cayley`) feeding `summit-derangements-stirling-cayley` (Derangements, Stirling, Eulerian, Cayley Trees & Erdős–Szekeres):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 9/18) -/
def w12_s0d_0664_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((9 : ℝ) / (18 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((18 : ℝ) / (18 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0664_spec := by
  intro n x
  have hid : (∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i)^2) - (∑ i : Fin n, x i)^2) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ((x i)^2 + (x j)^2 - 2 * x i * x j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  rw [hid]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
