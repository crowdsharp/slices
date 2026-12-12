/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-brenier-fenchel-young-legendre-duality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-brenier-fenchel-young-legendre-duality/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brenier–Legendre Convex Duality Identity (φ(x) + φ*(y) ≥ x·y with Equality at Subgradient y = φ'(x))
CrowdSharp Stage 0 structural lemma `lemma-pde-brenier-fenchel-young-legendre-duality` feeding `summit-brenier-optimal-transport`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-brenier-fenchel-young-legendre-duality`. -/
def lemma_statement : Prop :=
  ∀ x y : ℝ, (x ^ 2 / 2) + (y ^ 2 / 2) ≥ x * y ∧ ((x ^ 2 / 2) + (x ^ 2 / 2) = x * x)

theorem target_lemma : lemma_statement := by
  intro x y
  exact ⟨by nlinarith only [sq_nonneg (x-y)], by ring⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
