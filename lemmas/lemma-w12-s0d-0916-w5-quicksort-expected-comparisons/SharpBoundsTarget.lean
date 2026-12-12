import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0916_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0916_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0916-w5-quicksort-expected-comparisons`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0916-w5-quicksort-expected-comparisons/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0916-w5-quicksort-expected-comparisons`) feeding `summit-w5-quicksort-expected-comparisons` (Randomized Quicksort Expected Comparisons 2(n+1)H_n - 4n Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (15/39, 24/39)) -/
def w12_s0d_0916_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((15 : ℝ) / (39 : ℝ)) * (u i) ^ 2 + ((24 : ℝ) / (39 : ℝ)) * (v i) ^ 2 -
      (((15 : ℝ) / (39 : ℝ)) * u i + ((24 : ℝ) / (39 : ℝ)) * v i) ^ 2)) =
      ((360 : ℝ) / (1521 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0916_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
