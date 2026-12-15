/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0759_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0759_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0759-perfect-codes-hamming-golay`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0759-perfect-codes-hamming-golay/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0759-perfect-codes-hamming-golay`) feeding `summit-perfect-codes-hamming-golay` (Perfect Error-Correcting Codes (Hamming, Binary & Ternary Golay) Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (22/42, 20/42)) -/
def w12_s0d_0759_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((22 : ℝ) / (42 : ℝ)) * (u i) ^ 2 + ((20 : ℝ) / (42 : ℝ)) * (v i) ^ 2 -
      (((22 : ℝ) / (42 : ℝ)) * u i + ((20 : ℝ) / (42 : ℝ)) * v i) ^ 2)) =
      ((440 : ℝ) / (1764 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0759_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
