import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.StarGraph12NeighborSumPaletteBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : StarGraph12NeighborSumPaletteBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/star-graph-12-neighbor-sum-palette/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Non-K₂ Star Graph K_{1,m} (m ≥ 2) Neighbor-Sum Distinguishing Palette Ceiling (C = 2) (`star-graph-12-neighbor-sum-palette`):
    Exact sharp palette ceiling C = 1 on stars K_{1,m} (m >= 2) where unit weights give center sum m > 1. -/
def StarGraph12NeighborSumPaletteBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ m : ℕ, 2 ≤ m →
    ∃ w : Fin m → ℕ,
      (∀ i : Fin m, 1 ≤ w i ∧ (w i : ℝ) ≤ C) ∧
      (∀ j : Fin m, (∑ i : Fin m, w i) ≠ w j)

theorem target_bound : StarGraph12NeighborSumPaletteBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro m hm
  refine ⟨fun _ => 1, fun _ => ⟨le_rfl, by norm_num⟩, fun _ => ?_⟩
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin, Nat.mul_one]
  change m ≠ 1
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
