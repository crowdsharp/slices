/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PentagonTensorSquareChromaticFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PentagonTensorSquareChromaticFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/pentagon-tensor-square-chromatic-exact/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Chromatic Number of the Pentagon Tensor Square C₅ × C₅ (χ(C₅ × C₅) = 3) (`pentagon-tensor-square-chromatic-exact`):
    Exact lower bound C = 3 on the number of colors needed to properly color C₅ × C₅. -/
def PentagonTensorSquareChromaticFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (k : ℕ) (c : Fin 5 × Fin 5 → Fin k),
    (∀ p q : Fin 5 × Fin 5,
      (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) → c p ≠ c q) →
    C ≤ (k : ℝ)

private theorem adj_cycle {u v : Fin 5} :
    (SimpleGraph.cycleGraph 5).Adj u v ↔ u+1=v ∨ v+1=u := by
  rw [SimpleGraph.cycleGraph_adj (n:=3)]
  constructor
  · rintro (h|h)
    · right
      rw [← h,add_sub_cancel]
    · left
      rw [← h,add_sub_cancel]
  · rintro (h|h)
    · right
      rw [← h,add_sub_cancel_left]
    · left
      rw [← h,add_sub_cancel_left]

theorem target_bound : PentagonTensorSquareChromaticFloor 3 := by
  refine ⟨by norm_num,?_⟩
  intro k c hc
  let colr : (SimpleGraph.cycleGraph 5).Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun u => c (u,u)) (fun h =>
      let h' := adj_cycle.mp h
      hc _ _ ⟨h',h'⟩)
  have hb := colr.colorable.chromaticNumber_le
  rw [SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at hb
  simp only [Fintype.card_fin] at hb
  exact_mod_cast hb

theorem coefficient_ceiling (C : ℝ) (h : PentagonTensorSquareChromaticFloor C) : C ≤ 3 := by
  let colr := SimpleGraph.cycleGraph.tricoloring 5
  exact h.2 3 (fun p => colr p.1) (fun p q h => colr.valid (adj_cycle.mpr h.1))

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
