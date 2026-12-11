/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/b64-brouwer-1d-fixed-point/ (exclude .lake/) -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace SharpBounds

/-- 1D Brouwer fixed-point theorem on `[0, 1]`: `∃ x ∈ [0, 1], |f x - x| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) →
    ∃ x ∈ Set.Icc (0 : ℝ) 1, |f x - x| ≤ C

theorem target_bound : target_pred 0 := by
  intro f hf hm
  obtain ⟨x, hx, hfixed⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hf zero_le_one hm
  change f x = x at hfixed
  exact ⟨x, hx, by rw [hfixed, sub_self, abs_zero]⟩

#print axioms target_bound

end SharpBounds
