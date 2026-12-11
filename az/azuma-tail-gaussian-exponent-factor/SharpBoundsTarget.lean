/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AzumaTailGaussianExponentFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AzumaTailGaussianExponentFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/az/azuma-tail-gaussian-exponent-factor/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Azuma–Hoeffding Tail Legendre Exponent Factor (inf_{s>0} (−s t + s² V / 2) ≤ −C · t² / V) (`azuma-tail-gaussian-exponent-factor`):
    Exact sharp Fenchel exponent constant C = 1/2 in the Azuma-Hoeffding concentration bound exp(-C * t^2 / V). -/
def AzumaTailGaussianExponentFactorBound (C : ℝ) : Prop :=
  ∀ (t V : ℝ), 0 < t → 0 < V →
    ∃ s : ℝ, 0 < s ∧ Real.exp (-s * t + ((s ^ 2) * V) / 2) ≤ Real.exp (-C * (t ^ 2) / V)

theorem target_bound : AzumaTailGaussianExponentFactorBound (1/2) := by
  intro t V ht hV
  refine ⟨t/V, div_pos ht hV, Real.exp_le_exp.mpr ?_⟩
  have he : -(t/V)*t+(t/V)^2*V/2 = -(1/2:ℝ)*t^2/V := by
    field_simp [hV.ne']
    ring
  rw [he]

theorem coefficient_ceiling (C : ℝ) (h : AzumaTailGaussianExponentFactorBound C) : C ≤ 1/2 := by
  obtain ⟨s, _, hs⟩ := h 1 1 (by norm_num) (by norm_num)
  have hreal := Real.exp_le_exp.mp hs
  norm_num at hreal
  nlinarith [sq_nonneg (s-1)]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
