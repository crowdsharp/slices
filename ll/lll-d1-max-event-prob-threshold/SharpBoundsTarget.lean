/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LllD1MaxEventProbThresholdBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LllD1MaxEventProbThresholdBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ll/lll-d1-max-event-prob-threshold/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Degree-1 Lovász Local Lemma Maximum Event-Probability Threshold (p ≤ C ⟹ ∃ x ∈ [0,1), p ≤ x(1−x)) (`lll-d1-max-event-prob-threshold`):
    Exact sharp probability threshold C = 1/4 for the d = 1 Lovasz Local Lemma witness condition p <= x(1 - x). -/
def LllD1MaxEventProbThresholdBound (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ p : ℝ, 0 ≤ p → p ≤ C →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ p ≤ x * (1 - x)

theorem target_bound : LllD1MaxEventProbThresholdBound (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  intro p _ hp
  exact ⟨1/2, by norm_num, by norm_num, by linarith⟩

theorem coefficient_ceiling (C : ℝ) (h : LllD1MaxEventProbThresholdBound C) : C ≤ 1/4 := by
  obtain ⟨x, _, _, hx⟩ := h.2 C h.1 le_rfl
  nlinarith [sq_nonneg (x - 1/2)]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
