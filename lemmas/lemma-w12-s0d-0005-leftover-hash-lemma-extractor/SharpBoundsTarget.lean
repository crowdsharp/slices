/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0005_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0005_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0005-leftover-hash-lemma-extractor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0005-leftover-hash-lemma-extractor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0005-leftover-hash-lemma-extractor`) feeding `summit-leftover-hash-lemma-extractor` (Impagliazzo–Levin–Luby Leftover Hash Lemma (2-Universal Randomness Extraction)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (6/8, 2/8)) -/
def w12_s0d_0005_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((6 : ℝ) / (8 : ℝ)) * (u i) ^ 2 + ((2 : ℝ) / (8 : ℝ)) * (v i) ^ 2 -
      (((6 : ℝ) / (8 : ℝ)) * u i + ((2 : ℝ) / (8 : ℝ)) * v i) ^ 2)) =
      ((12 : ℝ) / (64 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0005_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
