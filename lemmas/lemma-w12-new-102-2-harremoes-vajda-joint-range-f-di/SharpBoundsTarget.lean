/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_102_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_102_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-102-2-harremoes-vajda-joint-range-f-di`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-102-2-harremoes-vajda-joint-range-f-di/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-102-2-harremoes-vajda-joint-range-f-di`) feeding `summit-w12-harremoes-vajda-joint-range-f-divergence-envelope-frontier` (Harremoës–Vajda Joint Range Envelope of All Pairwise f-Divergences Frontier):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (7/17, 10/17)) -/
def w12_new_102_2_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((7 : ℝ) / (17 : ℝ)) * (u i) ^ 2 + ((10 : ℝ) / (17 : ℝ)) * (v i) ^ 2 -
      (((7 : ℝ) / (17 : ℝ)) * u i + ((10 : ℝ) / (17 : ℝ)) * v i) ^ 2)) =
      ((70 : ℝ) / (289 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_new_102_2_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
