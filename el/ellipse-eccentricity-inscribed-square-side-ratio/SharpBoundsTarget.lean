import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.EllipseEccentricityInscribedSquareSideRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : EllipseEccentricityInscribedSquareSideRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/ellipse-eccentricity-inscribed-square-side-ratio/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Axis-Aligned Ellipse x²/a² + y²/b² = 1 Unique Inscribed Square Side-to-Harmonic-Diagonal Ratio (s² · (1/a² + 1/b²) = C = 4) (`ellipse-eccentricity-inscribed-square-side-ratio`):
    Exact invariant C = 4 satisfied by the inscribed square of every ellipse x^2/a^2 + y^2/b^2 = 1. -/
def EllipseEccentricityInscribedSquareSideRatioBound (C : ℝ) : Prop :=
  C ≤ 4 ∧
  ∀ a b : ℝ, 0 < a → 0 < b →
    ∃ p₀ p₁ p₂ p₃ : Fin 2 → ℝ,
      (∀ p ∈ ([p₀, p₁, p₂, p₃] : List (Fin 2 → ℝ)),
        ((p 0) ^ 2) / (a ^ 2) + ((p 1) ^ 2) / (b ^ 2) = 1) ∧
      let dx := p₁ 0 - p₀ 0
      let dy := p₁ 1 - p₀ 1
      (p₃ 0 = p₀ 0 - dy ∧ p₃ 1 = p₀ 1 + dx) ∧
      (p₂ 0 = p₁ 0 - dy ∧ p₂ 1 = p₁ 1 + dx) ∧
      C ≤ ((dx ^ 2) + (dy ^ 2)) * ((1 / (a ^ 2)) + (1 / (b ^ 2)))

theorem target_bound : EllipseEccentricityInscribedSquareSideRatioBound (4) := by
  refine ⟨le_rfl, ?_⟩
  intro a b ha hb
  let u : ℝ := 1 / a^2 + 1 / b^2
  have hu : 0 < u := by dsimp only [u]; positivity
  let r := Real.sqrt u⁻¹
  have hsq : r^2 = u⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hu.le)
  have hm : r^2 * u = 1 := by rw [hsq, inv_mul_cancel₀ hu.ne']
  have hE : r^2 / a^2 + r^2 / b^2 = 1 := by
    rw [← hm]
    dsimp only [u]
    ring
  refine ⟨![-r, -r], ![r, -r], ![r, r], ![-r, r], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change (-r)^2 / a^2 + (-r)^2 / b^2 = 1
      simpa only [neg_sq] using hE
    · change r^2 / a^2 + (-r)^2 / b^2 = 1
      simpa only [neg_sq] using hE
    · exact hE
    · change (-r)^2 / a^2 + r^2 / b^2 = 1
      simpa only [neg_sq] using hE
  · intro dx dy
    change ((-r = -r - (-r - -r)) ∧ (r = -r + (r - -r))) ∧
      ((r = r - (-r - -r)) ∧ (r = -r + (r - -r))) ∧
      (4 : ℝ) ≤ ((r - -r)^2 + (-r - -r)^2) * u
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, le_of_eq ?_⟩
    calc
      _ = 4 * (r^2 * u) := by rw [hm, mul_one]
      _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
