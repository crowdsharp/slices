/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b84-chsh-quantum-win-prob/ (exclude .lake/) -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- @donor: real-inner-product-chsh-bound | Four norm-bounded vectors satisfy the sharp Tsirelson CHSH inequality in any real inner-product space. -/
section CrowdSharpDonor

open scoped InnerProductSpace

theorem real_inner_product_chsh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a₀ a₁ b₀ b₁ : E) (ha₀ : ‖a₀‖ ≤ 1) (ha₁ : ‖a₁‖ ≤ 1)
    (hb₀ : ‖b₀‖ ≤ 1) (hb₁ : ‖b₁‖ ≤ 1) :
    abs (⟪a₀, b₀⟫_ℝ + ⟪a₀, b₁⟫_ℝ + ⟪a₁, b₀⟫_ℝ - ⟪a₁, b₁⟫_ℝ) ≤
      2 * Real.sqrt 2 := by
  have h0 := (sq_le_sq₀ (norm_nonneg b₀) (by norm_num : (0 : ℝ) ≤ 1)).2 hb₀
  have h1 := (sq_le_sq₀ (norm_nonneg b₁) (by norm_num : (0 : ℝ) ≤ 1)).2 hb₁
  have hs := parallelogram_law_with_norm ℝ b₀ b₁
  have hnorm : ‖b₀ + b₁‖ + ‖b₀ - b₁‖ ≤ 2 * Real.sqrt 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have hsq := sq_nonneg (‖b₀ + b₁‖ - ‖b₀ - b₁‖)
    have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h0, h1, hs, hsq, hr]
  rw [add_sub_assoc, ← inner_add_right, ← inner_sub_right]
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans hnorm)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha₀)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha₁)

example : |(1 : ℝ) + 1 + 1 - 1| ≤ 2 * Real.sqrt 2 := by
  simpa using real_inner_product_chsh (1 : ℝ) 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CrowdSharpDonor
/- @end_donor -/


namespace SharpBounds

/-- Optimal quantum CHSH game winning probability `(2 + Real.sqrt 2) / 4 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (2 + Real.sqrt 2) / 4
  (∑ j ∈ Finset.range 7, (1 : ℕ)) = 7 ∧
  (C ≤ p)

theorem target_bound : target_pred (42677669529663688110021 / 50000000000000000000000) := by
  refine ⟨by simp, ?_⟩
  change (42677669529663688110021 / 50000000000000000000000 : ℝ) ≤ (2 + Real.sqrt 2) / 4
  have h := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 17677669529663688110021 / 12500000000000000000000)
    (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
