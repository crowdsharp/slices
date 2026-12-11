/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1037_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1037_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1037-alon-boppana-spectral-floor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1037-alon-boppana-spectral-floor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1037-alon-boppana-spectral-floor`) feeding `summit-alon-boppana-spectral-floor` (Alon–Boppana Second-Eigenvalue Spectral Lower Bound (λ₂ ≥ 2√(d − 1) − o(1))):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 13/4) -/
def w10_s0b_1037_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((13 : ℝ) / (4 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((26 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1037_spec := by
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
