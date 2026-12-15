import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hasse's Theorem on `y² = x³ + x + 1` over `𝔽_13`:
    `|N_13 - (13 + 1)| ≤ C · √13` (where `N_13 = 1 + |{(x,y) : y² = x³ + x + 1}|`, exact Hasse `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  let pts := 1 + (Finset.univ.filter (fun q : ZMod 13 × ZMod 13 =>
    q.2 ^ 2 = q.1 ^ 3 + q.1 + 1)).card
  |((pts : ℝ) - (13 + 1 : ℝ))| ≤ C * Real.sqrt (13 : ℝ)

theorem target_bound : target_pred (11094004/10000000) := by
  dsimp only [target_pred]
  have hc : (Finset.univ.filter (fun q : ZMod 13 × ZMod 13 => q.2 ^ 2 = q.1 ^ 3 + q.1 + 1)).card = 17 := by decide
  have hs : (4 / (11094004/10000000) : ℝ) ≤ Real.sqrt 13 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  norm_num [hc] <;> linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
