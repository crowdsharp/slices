import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_two_unit_circles_at_most_two_intersections/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Planar Unit-Distance Graph K_{2,3}-Freeness (Two Distinct Unit Circles Intersect in ≤ 2 Points) (`lemma-two-unit-circles-at-most-two-intersections`): Subtracting (x − a)² + (y − a')² = 1 and (x − b)² + (y − b')² = 1 restricts common unit neighbors of a ≠ b to the perpendicular bisector line, whose quadratic intersection with a unit circle has ≤ 2 roots! -/
def lemma_two_unit_circles_at_most_two_intersections_spec : Prop :=
  ∀ (a b p₀ p₁ p₂ : Fin 2 → ℝ),
    a ≠ b →
    ((p₀ 0 - a 0) ^ 2 + (p₀ 1 - a 1) ^ 2 = 1 ∧ (p₀ 0 - b 0) ^ 2 + (p₀ 1 - b 1) ^ 2 = 1) →
    ((p₁ 0 - a 0) ^ 2 + (p₁ 1 - a 1) ^ 2 = 1 ∧ (p₁ 0 - b 0) ^ 2 + (p₁ 1 - b 1) ^ 2 = 1) →
    ((p₂ 0 - a 0) ^ 2 + (p₂ 1 - a 1) ^ 2 = 1 ∧ (p₂ 0 - b 0) ^ 2 + (p₂ 1 - b 1) ^ 2 = 1) →
    p₀ = p₁ ∨ p₀ = p₂ ∨ p₁ = p₂

private theorem twoCircle {a b p₀ p₁ p₂ : Fin 2 → ℝ} (hab : a ≠ b)
    (h₀ : ((p₀ 0 - a 0) ^ 2 + (p₀ 1 - a 1) ^ 2 = 1 ∧ (p₀ 0 - b 0) ^ 2 + (p₀ 1 - b 1) ^ 2 = 1))
    (h₁ : ((p₁ 0 - a 0) ^ 2 + (p₁ 1 - a 1) ^ 2 = 1 ∧ (p₁ 0 - b 0) ^ 2 + (p₁ 1 - b 1) ^ 2 = 1))
    (h₂ : ((p₂ 0 - a 0) ^ 2 + (p₂ 1 - a 1) ^ 2 = 1 ∧ (p₂ 0 - b 0) ^ 2 + (p₂ 1 - b 1) ^ 2 = 1)) :
    p₀ = p₁ ∨ p₀ = p₂ ∨ p₁ = p₂ := by
  let E (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hE : Function.Injective E := WithLp.toLp_injective 2
  have hd (x y : Fin 2 → ℝ) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1) :
      dist (E x) (E y) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change Real.sqrt (dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2) = 1
    simp only [Real.dist_eq, sq_abs, h, Real.sqrt_one]
  by_cases h01 : p₀ = p₁
  · exact Or.inl h01
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have he := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim
    (fun h => hab (hE h)) (fun h => h01 (hE h))
    (hd p₀ a h₀.1) (hd p₁ a h₁.1) (hd p₂ a h₂.1) (hd p₀ b h₀.2) (hd p₁ b h₁.2) (hd p₂ b h₂.2)
  exact Or.inr (he.imp (fun h => (hE h).symm) (fun h => (hE h).symm))

theorem target_lemma : lemma_two_unit_circles_at_most_two_intersections_spec := by
  intro a b u v w h h₁ h₂ h₃
  exact twoCircle h h₁ h₂ h₃

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
