/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0025_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0025_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0025-shannon-kraft-source-coding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0025-shannon-kraft-source-coding/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0025-shannon-kraft-source-coding`) feeding `summit-shannon-kraft-source-coding` (Kraft–McMillan Prefix-Code Inequality & Shannon Noiseless Source-Coding Sandwich (H(P) ≤ L < H(P) + 1)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (26/28, 2/28)) -/
def w12_s0d_0025_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((26 : ℝ) / (28 : ℝ)) * (u i) ^ 2 + ((2 : ℝ) / (28 : ℝ)) * (v i) ^ 2 -
      (((26 : ℝ) / (28 : ℝ)) * u i + ((2 : ℝ) / (28 : ℝ)) * v i) ^ 2)) =
      ((52 : ℝ) / (784 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0025_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
