import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0324_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0324_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0324-w8-central-walk-return`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0324-w8-central-walk-return/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0324-w8-central-walk-return`) feeding `summit-w8-central-walk-return` (1D Simple Random Walk Return Probability u_{2n} = C(2n,n)/4^n Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (38, 9)) -/
def w10_s0b_0324_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((38 : ℝ) * u i - (9 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((38 : ℝ) * u i + (9 : ℝ) * v i) * |(38 : ℝ) * u i - (9 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0324_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  let a : ℝ := 38 * u i
  let b : ℝ := 9 * v i
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (h i).1
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (h i).2
  change (a-b)^2 ≤ (a+b)*|a-b|
  have hab : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |a-b| * |a-b| := by rw [← pow_two, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
