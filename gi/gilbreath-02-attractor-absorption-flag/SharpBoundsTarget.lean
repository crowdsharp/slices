import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Gilbreath02AttractorAbsorptionFlagBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Gilbreath02AttractorAbsorptionFlagBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gi/gilbreath-02-attractor-absorption-flag/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Proth–Gilbreath–Odlyzko {1} × {0, 2}^ℕ Absorbing Attractor Leading Entry (d'₀ = C = 1) (`gilbreath-02-attractor-absorption-flag`):
    Exact leading term C = 1 preserved under iterated absolute differences of {1} x {0, 2}^N. -/
def Gilbreath02AttractorAbsorptionFlagBound (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ d : ℕ → ℕ,
    d 0 = 1 → (∀ k : ℕ, d (k + 1) = 0 ∨ d (k + 1) = 2) →
    let d' : ℕ → ℕ := fun k => Int.natAbs ((d (k + 1) : ℤ) - (d k : ℤ))
    C ≤ (d' 0 : ℝ) ∧ d' 0 = 1 ∧ (∀ k : ℕ, d' (k + 1) = 0 ∨ d' (k + 1) = 2)

theorem target_bound : Gilbreath02AttractorAbsorptionFlagBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro d h₀ ht d'
  have hfirst : d' 0 = 1 := by
    change Int.natAbs ((d 1 : ℤ) - (d 0 : ℤ)) = 1
    rw [h₀]
    rcases ht 0 with h | h <;> rw [show d 1 = _ from h] <;> decide
  refine ⟨by rw [hfirst]; norm_num, hfirst, ?_⟩
  intro k
  dsimp only [d']
  rcases ht (k + 1) with h | h <;> rcases ht k with h' | h' <;> rw [h, h'] <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
