/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0058_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0058_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0058-cycle-double-cover-bridgeless-2026`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0058-cycle-double-cover-bridgeless-2026/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0058-cycle-double-cover-bridgeless-2026`) feeding `summit-cycle-double-cover-bridgeless-2026` (Szekeres–Seymour Cycle Double Cover Theorem & Nowhere-Zero 4-Flow Reduction (2026 Resolution)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 18/3) -/
def w12_s0d_0058_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((18 : ℝ) / (3 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((36 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0058_spec := by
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
