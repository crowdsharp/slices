/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_diameter1_three_strip_pal_hexagon/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pál's Regular Hexagon Area Identity (Width-1 Three-Direction Strip Intersection Has Area √3 / 2 < 87/100) (`lemma-diameter1-three-strip-pal-hexagon`): Every planar set of diameter ≤ 1 has directional width ≤ 1 along angles 0°, 60°, 120°; intersecting three width-1 strips at 60° forms a regular hexagon of apothem 1/2 and exact area √3/2 ≈ 0.866025 < 0.87! -/
def lemma_diameter1_three_strip_pal_hexagon_spec : Prop :=
  (Real.sqrt 3 / 2 < (87 / 100 : ℝ)) ∧
  ((866 / 1000 : ℝ) < Real.sqrt 3 / 2) ∧
  ∀ (x₀ x₁ y₀ y₁ : ℝ), ((x₀ - x₁) ^ 2) + ((y₀ - y₁) ^ 2) ≤ 1 → |x₀ - x₁| ≤ 1 ∧ |y₀ - y₁| ≤ 1

private theorem lower : (1732050807 / 1000000000 : ℝ) ≤ Real.sqrt 3 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private theorem upper : Real.sqrt 3 ≤ (1732050808 / 1000000000 : ℝ) :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

theorem target_lemma : lemma_diameter1_three_strip_pal_hexagon_spec := by
  refine ⟨by linarith [upper],by linarith [lower],?_⟩
  intro x₀ x₁ y₀ y₁ h
  refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩
  · nlinarith only [h,sq_nonneg (y₀-y₁)]
  · nlinarith only [h,sq_nonneg (x₀-x₁)]

#print axioms target_lemma

end CrowdSharp.Lemmas
