import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Tauto

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Median-of-Three Deterministic Majority Accuracy Lemma (2 of 3 Within ε ⟹ Median Within ε) (`lemma-median-of-three-majority-accuracy`): Whenever at least two of three real estimates fall inside [μ − ε, μ + ε], their median max(min(y₀, y₁), min(max(y₀, y₁), y₂)) also falls inside [μ − ε, μ + ε]. -/
def lemma_median_of_three_majority_accuracy_spec : Prop :=
  ∀ (y0 y1 y2 a b : ℝ),
    a ≤ b →
    ((a ≤ y0 ∧ y0 ≤ b ∧ a ≤ y1 ∧ y1 ≤ b) ∨
     (a ≤ y0 ∧ y0 ≤ b ∧ a ≤ y2 ∧ y2 ≤ b) ∨
     (a ≤ y1 ∧ y1 ≤ b ∧ a ≤ y2 ∧ y2 ≤ b)) →
    a ≤ max (min y0 y1) (min (max y0 y1) y2) ∧
      max (min y0 y1) (min (max y0 y1) y2) ≤ b

theorem target_lemma : lemma_median_of_three_majority_accuracy_spec := by
  intro x y z a b _ h
  simp only [le_max_iff,le_min_iff,max_le_iff,min_le_iff]
  tauto

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
