/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0380_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0380_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0380-w6-handshaking-even-odd-vertices`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0380-w6-handshaking-even-odd-vertices/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0380-w6-handshaking-even-odd-vertices`) feeding `summit-w6-handshaking-even-odd-vertices` (Euler's Handshaking Lemma (Sum of Degrees Equals 2|E|; Even Number of Odd-Degree Vertices)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 12/11) -/
def w12_s0d_0380_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((12 : ℝ) / (11 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((24 : ℝ) / (11 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0380_spec := by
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
