import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Gronwall Area Theorem Implication (∑_{n≥1} n |b_n|² ≤ 1 ⟹ |b₁| ≤ 1 ⟹ |a₂| ≤ 2) (`lemma-bieberbach-area-theorem-a2`):
    Connects Gronwall's Area Theorem |b₁| ≤ 1 for the odd square-root transform directly to Bieberbach's |a₂| ≤ 2. -/
def lemma_bieberbach_area_theorem_a2_spec : Prop :=
  ∀ (b1 : ℝ), b1 ^ 2 ≤ 1 → |(-2 : ℝ) * b1| ≤ 2

theorem target_lemma : lemma_bieberbach_area_theorem_a2_spec := by
  intro b h
  have hab : |b| ≤ 1 := abs_le.mpr ⟨by nlinarith only [h,sq_nonneg (b+1)], by nlinarith only [h,sq_nonneg (b-1)]⟩
  rw [abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  linarith only [hab]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
