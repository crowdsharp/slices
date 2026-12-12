import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b80-hamming-metric-triangle/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Hamming metric triangle inequality on `Fin 3 → Bool`: `d_H(x, z) ≤ C * (d_H(x, y) + d_H(y, z))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y z : Fin 3 → Bool,
    ((Finset.univ.filter (fun i => x i ≠ z i)).card : ℝ)
      ≤ C * (((Finset.univ.filter (fun i => x i ≠ y i)).card : ℝ)
           + ((Finset.univ.filter (fun i => y i ≠ z i)).card : ℝ))

theorem target_bound : target_pred (1) := by
  intro x y z
  let A := Finset.univ.filter (fun i => x i ≠ z i)
  let B := Finset.univ.filter (fun i => x i ≠ y i)
  let D := Finset.univ.filter (fun i => y i ≠ z i)
  have hs : A ⊆ B ∪ D := by
    intro i hi
    have hxz := (Finset.mem_filter.mp hi).2
    apply Finset.mem_union.mpr
    by_cases hxy : x i = y i
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hyz => hxz (hxy.trans hyz)⟩
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  have hc : A.card ≤ B.card + D.card := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  change (A.card : ℝ) ≤ 1 * ((B.card : ℝ) + (D.card : ℝ))
  rw [one_mul]
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
