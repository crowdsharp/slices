/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BpgVaughanExponentBalance (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BpgVaughanExponentBalance (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bp/bpg-vaughan-type-ii-exponent-balance/ (exclude .lake/) -/

import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Bounded Prime Gaps Stepping-Stone Constant — Vaughan Identity Type I / Type II Bilinear Saving Exponent θ ≥ C (Optimal θ = 1/2) (`bpg-vaughan-type-ii-exponent-balance`):
    Exact exponent balance in Vaughan's decomposition of Λ(n) showing Type I and Type II bilinear bounds meet at level of distribution θ = 1/2. -/
def BpgVaughanExponentBalance (C : ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α ≤ (1 / 2 : ℝ) ∧ C ≤ min ((1 / 2 : ℝ)) (1 - α)

theorem target_bound : BpgVaughanExponentBalance (1 / 2 : ℝ) := by
  refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
  exact le_min le_rfl (by norm_num)

#print axioms target_bound

end SharpBounds
