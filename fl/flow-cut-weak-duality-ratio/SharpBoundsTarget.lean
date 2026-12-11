/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FlowCutWeakDualityRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FlowCutWeakDualityRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fl/flow-cut-weak-duality-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Max-Flow Min-Cut Weak-Duality Ratio val(f) ≤ C · cap(S, S̅) (`flow-cut-weak-duality-ratio`):
    Sharp weak-duality constant C = 1 in Ford–Fulkerson max-flow min-cut theory. -/
def FlowCutWeakDualityRatioBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (s t : Fin n) (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    s ∈ S → t ∉ S →
    (∀ u v : Fin n, 0 ≤ flow u v ∧ flow u v ≤ cap u v) →
    (∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) →
    ((∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s)) ≤
      C * (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v)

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

theorem target_bound : FlowCutWeakDualityRatioBound 1 := by
  intro n s t cap flow S hs ht hf hc
  rw [cutFlux s t flow S hs ht hc, one_mul]
  have hn : 0 ≤ ∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hf u v).1
  have hcap : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) ≤
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hf u v).2
  linarith

#print axioms target_bound

end SharpBounds
