/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0748_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0748_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0748-proof-complexity-sat-resolution`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0748-proof-complexity-sat-resolution/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0748-proof-complexity-sat-resolution`) feeding `summit-proof-complexity-sat-resolution` (3-SAT Thresholds, Pigeonhole Resolution & Proof Complexity Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (11/31, 20/31)) -/
def w12_s0d_0748_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((11 : ℝ) / (31 : ℝ)) * (u i) ^ 2 + ((20 : ℝ) / (31 : ℝ)) * (v i) ^ 2 -
      (((11 : ℝ) / (31 : ℝ)) * u i + ((20 : ℝ) / (31 : ℝ)) * v i) ^ 2)) =
      ((220 : ℝ) / (961 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0748_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
