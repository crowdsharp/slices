/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FlowResidualOptimalityGapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FlowResidualOptimalityGapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fl/flow-residual-optimality-gap/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Ford–Fulkerson Residual-Closure Min-Cut Duality Gap (`flow-residual-optimality-gap`):
    Exact zero duality gap C = 0 between flow value and residually closed cut capacity. -/
def FlowResidualOptimalityGapBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (s t : Fin n) (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    s ∈ S → t ∉ S →
    (∀ u v : Fin n, 0 ≤ flow u v ∧ flow u v ≤ cap u v) →
    (∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) →
    (∀ u ∈ S, ∀ v : Fin n, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) →
    (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v) - ((∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s)) ≤ C

private theorem cutFlux {n : ℕ} (s t : Fin n) (flow : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (hs : s ∈ S) (ht : t ∉ S)
    (hc : ∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) :
    (∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s) =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) -
      (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) := by
  classical
  have split (f : Fin n → ℝ) : (∑ v ∈ Finset.univ \ S, f v) + (∑ v ∈ S, f v) = ∑ v, f v :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have onlySource : (∑ u ∈ S, ((∑ v, flow u v) - (∑ v, flow v u))) =
      (∑ v, flow s v) - (∑ v, flow v s) := by
    apply Finset.sum_eq_single s
    · intro u hu hus
      exact sub_eq_zero.mpr (hc u hus (fun hut => ht (hut ▸ hu)))
    · exact fun h => (h hs).elim
  rw [← onlySource, Finset.sum_sub_distrib]
  simp_rw [← split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := Finset.univ \ S) (f := fun u v => flow v u),
    Finset.sum_comm (s := S) (t := S) (f := fun u v => flow v u)]
  ring

private theorem saturated {n : ℕ} (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (hf : ∀ u v, 0 ≤ flow u v ∧ flow u v ≤ cap u v)
    (hr : ∀ u ∈ S, ∀ v, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) :
    (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) -
      (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v := by
  classical
  have forward : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    exact le_antisymm (hf u v).2 (le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hv).2 (hr u hu v (Or.inl h)))
  have backward : (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    exact le_antisymm (le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hu).2 (hr v hv u (Or.inr h))) (hf u v).1
  rw [forward, backward, sub_zero]

theorem target_bound : FlowResidualOptimalityGapBound 0 := by
  refine ⟨le_rfl, ?_⟩
  intro n s t cap flow S hs ht hf hc hr
  rw [cutFlux s t flow S hs ht hc, saturated cap flow S hf hr, sub_self]

#print axioms target_bound

end SharpBounds
