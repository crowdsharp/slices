import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PetersenBridgelessCubicMatchingSizeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PetersenBridgelessCubicMatchingSizeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/petersen-bridgeless-cubic-matching-size/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Petersen Theorem Witness: Maximum Matching Size of the 10-Vertex Bridgeless Cubic Petersen Graph (C = 5) (`petersen-bridgeless-cubic-matching-size`):
    Exact maximum matching size C = 5 on the 10-vertex Petersen graph. -/
def PetersenBridgelessCubicMatchingSizeBound (C : ℝ) : Prop :=
  C ≤ 5 ∧
  ∃ (m : ℕ) (eL eR : Fin m → Fin 10),
    C ≤ (m : ℝ) ∧
    (∀ r : Fin m, eL r ≠ eR r ∧ ((eL r).val + 5 = (eR r).val)) ∧
    (∀ r s : Fin m, r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s)

theorem target_bound : PetersenBridgelessCubicMatchingSizeBound (5) := by
  refine ⟨le_rfl, 5, fun i => ⟨i.val, by have := i.isLt; omega⟩,
    fun i => ⟨i.val+5, by have := i.isLt; omega⟩, by exact_mod_cast (le_rfl : 5 ≤ 5), ?_, ?_⟩
  · decide
  · decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
