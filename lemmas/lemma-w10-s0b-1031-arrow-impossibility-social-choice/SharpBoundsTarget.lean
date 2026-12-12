/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1031_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1031_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1031-arrow-impossibility-social-choice`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1031-arrow-impossibility-social-choice/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem sq_sub_le_add_mul_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ (a+b)*|a-b| := by
  have hab : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1031-arrow-impossibility-social-choice`) feeding `summit-arrow-impossibility-social-choice` (Arrow's Impossibility Theorem (Unanimity + IIA ⇒ Dictatorship)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (7, 4)) -/
def w10_s0b_1031_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((7 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((7 : ℝ) * u i + (4 : ℝ) * v i) * |(7 : ℝ) * u i - (4 : ℝ) * v i|)

theorem target_lemma : w10_s0b_1031_spec := by
  intro n u v h
  exact Finset.sum_le_sum fun i _ => sq_sub_le_add_mul_abs
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (h i).1)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (h i).2)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
