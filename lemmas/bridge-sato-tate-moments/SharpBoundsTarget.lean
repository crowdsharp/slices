/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-sato-tate-moments/ -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

namespace CrowdSharp.Lemmas

/-- Normalization of the Sato–Tate semicircle measure: (2/π) ∫₀^π sin²(θ) dθ = 1. -/
def bridge_sato_tate_norm_spec : Prop :=
  (2 / Real.pi) * (∫ θ in Set.Icc (0 : ℝ) Real.pi, (Real.sin θ) ^ 2) = 1

theorem target_lemma : bridge_sato_tate_norm_spec := by
  unfold bridge_sato_tate_norm_spec
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_self, zero_add, sub_zero]
  field_simp [Real.pi_ne_zero]

#print axioms target_lemma

end CrowdSharp.Lemmas
