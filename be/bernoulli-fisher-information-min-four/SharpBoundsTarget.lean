/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BernoulliFisherInformationMinFour (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BernoulliFisherInformationMinFour (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/bernoulli-fisher-information-min-four/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimum Fisher Information of a Bernoulli(θ) Trial Over θ ∈ (0, 1) (min_{θ ∈ (0,1)} 1 / (θ(1 − θ)) = 4) (`bernoulli-fisher-information-min-four`):
    Largest constant C ≤ 4 lower-bounding 1/θ + 1/(1 − θ) for every θ ∈ (0, 1). -/
def BernoulliFisherInformationMinFour (C : ℝ) : Prop :=
  0 < C ∧
  ∀ θ : ℝ, 0 < θ → θ < 1 → C ≤ (1 / θ) + (1 / (1 - θ))

theorem target_bound : BernoulliFisherInformationMinFour 4 := by
  refine ⟨by norm_num,?_⟩
  intro θ hθ ht
  have hq : 0 < 1-θ := by linarith
  have he : (1/θ)+(1/(1-θ)) = 1/(θ*(1-θ)) := by field_simp [hθ.ne',hq.ne']; linarith
  rw [he,le_div_iff₀ (mul_pos hθ hq)]
  nlinarith only [sq_nonneg (θ-1/2)]

theorem coefficient_ceiling (C : ℝ) (h : BernoulliFisherInformationMinFour C) : C ≤ 4 := by
  have h' := h.2 (1/2) (by norm_num) (by norm_num)
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
