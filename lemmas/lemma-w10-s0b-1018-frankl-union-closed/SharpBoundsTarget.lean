/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1018_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1018_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1018-frankl-union-closed`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1018-frankl-union-closed/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1018-frankl-union-closed`) feeding `summit-frankl-union-closed` (Frankl's Union-Closed Sets Conjecture (1/2 Frequency Threshold)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 35/3) -/
def w10_s0b_1018_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((35 : ℝ) / (3 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((70 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1018_spec := by
  intro n x
  let S := ∑ i : Fin n, x i
  let Q := ∑ i : Fin n, (x i)^2
  have hinner (i : Fin n) : (∑ j : Fin n, (x i - x j)^2) =
      (n : ℝ) * (x i)^2 - (2 * x i) * S + Q := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, S, Q]
  have houter : (∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2) =
      2 * ((n : ℝ) * Q - S^2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    change (n : ℝ) * Q - 2 * S * S + (n : ℝ) * Q = 2 * ((n : ℝ) * Q - S^2)
    ring
  rw [houter]
  change _ = _ * ((n : ℝ) * Q - S^2)
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
