/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-faber-krahn-scaling-homogeneity-minus-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-faber-krahn-scaling-homogeneity-minus-2/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dirichlet First Eigenvalue Homothety Scaling λ₁(t Ω) = t⁻² λ₁(Ω) Preserves Dimensional Product |Ω|^{2/d} λ₁(Ω)
CrowdSharp Stage 0 structural lemma `lemma-pde-faber-krahn-scaling-homogeneity-minus-2` feeding `summit-dirichlet-faber-krahn-weyl`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-faber-krahn-scaling-homogeneity-minus-2`. -/
def lemma_statement : Prop :=
  ∀ t area lam : ℝ, 0 < t → (t ^ 2 * area) * (lam / t ^ 2) = area * lam

theorem target_lemma : lemma_statement := by
  intro t area lam ht
  field_simp [ht.ne'] <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
