/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-symplectic-vs-volume-squeezing-divergence-4d`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-symplectic-vs-volume-squeezing-divergence-4d/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# 4D Volume-Preserving vs. Symplectic Divergence (Linear Map (x₁,y₁,x₂,y₂) ↦ (ε x₁, ε y₁, x₂/ε, y₂/ε) Has det = 1 Yet Violates Symplectic Form dq₁∧dp₁ + dq₂∧dp₂ Unless ε = 1!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-symplectic-vs-volume-squeezing-divergence-4d` feeding `summit-w8-gromov-nonsqueezing-symplectic`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-symplectic-vs-volume-squeezing-divergence-4d`. -/
def lemma_statement : Prop :=
  ∀ eps : ℝ, 0 < eps → (eps * eps * (1 / eps) * (1 / eps) = 1) ∧ (eps ^ 2 = 1 ↔ eps = 1)

theorem target_lemma : lemma_statement := by
  intro eps h
  constructor
  · field_simp
  · constructor
    · intro hsq
      have hz : (eps - 1) * (eps + 1) = 0 := by nlinarith only [hsq]
      rcases mul_eq_zero.mp hz with e | e <;> linarith
    · rintro rfl
      norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
