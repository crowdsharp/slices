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
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0457_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0457_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0457-w5-quicksort-expected-comparisons`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0457-w5-quicksort-expected-comparisons/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0457-w5-quicksort-expected-comparisons`) feeding `summit-w5-quicksort-expected-comparisons` (Randomized Quicksort Expected Comparisons 2(n+1)H_n - 4n Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (28, 12)) -/
def w11_s0c_0457_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((28 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((12 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((28 : ℝ) * a₁ i) ^ 2 / ((12 : ℝ) * b₁ i) + ((28 : ℝ) * a₂ i) ^ 2 / ((12 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0457_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  have hb₁ : 0 < b₁ i := (h i).1
  have hb₂ : 0 < b₂ i := (h i).2
  field_simp (disch := positivity)
  nlinarith [sq_nonneg (a₁ i * b₂ i - a₂ i * b₁ i)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
