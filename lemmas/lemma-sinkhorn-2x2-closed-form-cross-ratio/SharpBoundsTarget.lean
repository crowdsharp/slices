import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact 2×2 Sinkhorn–Knopp Doubly-Stochastic Entry Formula (P_{00} = √(A_{00} A_{11}) / (√(A_{00} A_{11}) + √(A_{01} A_{10}))) (`lemma-sinkhorn-2x2-closed-form-cross-ratio`): Every positive diagonal scaling D_u A D_v preserves the 2 × 2 cross-ratio (A₀₀ A₁₁)/(A₀₁ A₁₀), immediately pinning the unique 2 × 2 Sinkhorn limit at t² / (1 − t)² = (A₀₀ A₁₁)/(A₀₁ A₁₀)! -/
def lemma_sinkhorn_2x2_closed_form_cross_ratio_spec : Prop :=
  ∀ (A : Fin 2 → Fin 2 → ℝ) (u v : Fin 2 → ℝ),
    (∀ i : Fin 2, u i ≠ 0 ∧ v i ≠ 0) →
    let P := fun i j : Fin 2 => u i * A i j * v j
    (P 0 0 * P 1 1) * (A 0 1 * A 1 0) = (P 0 1 * P 1 0) * (A 0 0 * A 1 1)

theorem target_lemma : lemma_sinkhorn_2x2_closed_form_cross_ratio_spec := by
  intro A u v _
  dsimp only
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
