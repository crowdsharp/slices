/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_square_midpoint_equal_diagonal_characterization/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Vaughan–Greene–Lobb Rectangle & Square Midpoint-Chord Characterization (4 Points Form a Rectangle iff Diagonals Share Midpoint & Equal Length) (`lemma-square-midpoint-equal-diagonal-characterization`): Proves the exact algebraic equivalence underpinning H. Vaughan's famous 1977 Möbius-strip proof that every C⁰ Jordan curve inscribes a rectangle: (A, B, C, D) is a rectangle with diagonals AC and BD iff unordered pairs {A, C} and {B, D} have identical midpoint (A + C)/2 = (B + D)/2 and identical chord length ‖A − C‖ = ‖B − D‖! -/
def lemma_square_midpoint_equal_diagonal_characterization_spec : Prop :=
  ∀ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ,
    ((a₀ + c₀ = b₀ + d₀) ∧ (a₁ + c₁ = b₁ + d₁) ∧
     (((a₀ - c₀) ^ 2) + ((a₁ - c₁) ^ 2) = ((b₀ - d₀) ^ 2) + ((b₁ - d₁) ^ 2))) ↔
    ((c₀ - b₀ = d₀ - a₀) ∧ (c₁ - b₁ = d₁ - a₁) ∧
     ((b₀ - a₀) * (d₀ - a₀) + (b₁ - a₁) * (d₁ - a₁) = 0))

theorem target_lemma : lemma_square_midpoint_equal_diagonal_characterization_spec := by
  intro a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨by linarith,by linarith,?_⟩
    have hc₀ : c₀=b₀+d₀-a₀ := by linarith
    have hc₁ : c₁=b₁+d₁-a₁ := by linarith
    rw [hc₀,hc₁] at h₂
    nlinarith only [h₂]
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨by linarith,by linarith,?_⟩
    have hc₀ : c₀=b₀+d₀-a₀ := by linarith
    have hc₁ : c₁=b₁+d₁-a₁ := by linarith
    rw [hc₀,hc₁]
    nlinarith only [h₂]

#print axioms target_lemma

end CrowdSharp.Lemmas
