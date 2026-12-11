/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/b64-borsuk-ulam-1d/ (exclude .lake/) -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- 1D Borsuk–Ulam theorem via IVT: continuous `f` with `f(-1) = -f(1)` has a zero (`|f x| ≤ C`, `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1) 1) → f (-1) = -f 1 →
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ C

theorem target_bound : target_pred 0 := by
  intro f hf h
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hz : (0 : ℝ) ∈ f '' Set.Icc (-1) 1 := by
    by_cases hs : 0 ≤ f 1
    · exact intermediate_value_Icc hab hf ⟨by linarith only [h, hs], hs⟩
    · exact intermediate_value_Icc' hab hf ⟨by linarith only [hs], by linarith only [h, hs]⟩
  obtain ⟨x, hx, hzero⟩ := hz
  exact ⟨x, hx, by rw [hzero, abs_zero]⟩

#print axioms target_bound

end SharpBounds
