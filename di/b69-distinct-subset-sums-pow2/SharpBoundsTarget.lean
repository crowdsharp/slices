import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- Exact `2^5 = 32` distinct subset sums for `{1, 2, 4, 8, 16}` (`C = 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 5
  C * ((2 : ℝ) ^ n) ≤ (((Finset.univ : Finset (Finset (Fin 5))).image (fun S => ∑ i ∈ S, 2 ^ i.1)).card : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  have h : (((Finset.univ : Finset (Finset (Fin 5))).image (fun S => ∑ i ∈ S, (2:ℕ) ^ i.1)).card) = 32 := by
    decide
  change (1:ℝ)*2^(5:ℕ) ≤ (((Finset.univ : Finset (Finset (Fin 5))).image
    (fun S => ∑ i ∈ S, (2:ℕ)^i.1)).card : ℝ)
  norm_num [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
