/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LllD2MaxEventProbThresholdBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LllD2MaxEventProbThresholdBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ll/lll-d2-max-event-prob-threshold/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Degree-2 Lovász Local Lemma Maximum Witness Threshold (p ≤ C ⟹ ∃ x ∈ [0,1), p ≤ x(1−x)²) (`lll-d2-max-event-prob-threshold`):
    Exact sharp probability threshold C = 4/27 for the d = 2 Lovasz Local Lemma witness condition p <= x(1 - x)^2. -/
def LllD2MaxEventProbThresholdBound (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ p : ℝ, 0 ≤ p → p ≤ C →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ p ≤ x * ((1 - x) ^ 2)

theorem target_bound : LllD2MaxEventProbThresholdBound (4 / 27) := by
  refine ⟨by norm_num, ?_⟩
  intro p _ hp
  exact ⟨1/3, by norm_num, by norm_num, by linarith⟩

theorem coefficient_ceiling (C : ℝ) (h : LllD2MaxEventProbThresholdBound C) : C ≤ 4/27 := by
  obtain ⟨x, _, hx, hh⟩ := h.2 C h.1 le_rfl
  have hg : (0:ℝ) ≤ (4/3 - x) * (x - 1/3)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
