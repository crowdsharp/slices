import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Keusch123TrianglePaletteFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Keusch123TrianglePaletteFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/keusch-123-triangle-palette-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Triangle K₃ Minimum Neighbor-Sum Distinguishing Edge-Weight Palette Size (C = 3) (`keusch-123-triangle-palette-floor`):
    Exact sharp lower bound C = 3 on the integer weight palette {1..K} needed to neighbor-sum distinguish K_3. -/
def Keusch123TrianglePaletteFloorBound (C : ℝ) : Prop :=
  ∀ (K w01 w02 w12 : ℕ),
    1 ≤ w01 → w01 ≤ K → 1 ≤ w02 → w02 ≤ K → 1 ≤ w12 → w12 ≤ K →
    (w01 + w02 ≠ w01 + w12) → (w01 + w02 ≠ w02 + w12) → (w01 + w12 ≠ w02 + w12) →
    C ≤ (K : ℝ)

theorem target_bound : Keusch123TrianglePaletteFloorBound (3) := by
  intro K a b c ha haK hb hbK hc hcK hab hac hbc
  have h : 3 ≤ K := by omega
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
