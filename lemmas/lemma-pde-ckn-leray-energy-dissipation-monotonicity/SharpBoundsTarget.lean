/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-ckn-leray-energy-dissipation-monotonicity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-ckn-leray-energy-dissipation-monotonicity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Leray–Hopf Energy Inequality Monotonicity (½‖u(t)‖² + ν ∫₀ᵗ ‖∇u‖² ≤ ½‖u₀‖² ⇒ ‖u(t)‖² ≤ ‖u₀‖² for ν ≥ 0)
CrowdSharp Stage 0 structural lemma `lemma-pde-ckn-leray-energy-dissipation-monotonicity` feeding `summit-w8-caffarelli-kohn-nirenberg-partial`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-ckn-leray-energy-dissipation-monotonicity`. -/
def lemma_statement : Prop :=
  ∀ e_t nu diss e0 : ℝ, 0 ≤ nu → 0 ≤ diss → e_t + nu * diss ≤ e0 → e_t ≤ e0

theorem target_lemma : lemma_statement := by
  intro et nu diss e0 hnu hdiss henergy
  exact (le_add_of_nonneg_right (mul_nonneg hnu hdiss)).trans henergy

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
