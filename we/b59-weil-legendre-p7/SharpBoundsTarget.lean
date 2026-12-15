import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hasse–Weil Bound on `y² = x³ - x` over `𝔽_7`:
    `|N_7 - 8| ≤ C · √7` (exact Hasse–Weil `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  let pts := 1 + (Finset.univ.filter (fun q : ZMod 7 × ZMod 7 => q.2 ^ 2 = q.1 ^ 3 - q.1)).card
  |((pts : ℝ) - 8)| ≤ C * Real.sqrt 7

theorem target_bound : target_pred (0) := by
  have hcount : (Finset.univ.filter
      (fun q : ZMod 7 × ZMod 7 => q.2 ^ 2 = q.1 ^ 3 - q.1)).card = 7 := by
    decide
  norm_num [target_pred, hcount]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
