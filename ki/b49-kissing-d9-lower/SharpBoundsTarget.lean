import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_9 ≥ C`:
    existence of `M` unit vectors in `ℝ^9` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 9 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 9, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 9, v i k * v j k) ≤ (1 : ℝ) / 2)

end SharpBounds

namespace SharpBounds

set_option maxHeartbeats 3200000 in
/-- Leech–Sloane's dimension-nine construction, coordinate order from spherical-codes.org/data/9/306. -/
private def rows : ℕ → Array (Array ℤ)
  | 0 => #[#[0, 0, 0, 0, 0, 0, 0, 0, -2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 2],
  #[0, 0, 0, 0, 0, 0, 0, -2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 2, 0],
  #[0, 0, 0, 0, 0, 0, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 2, 0, 0],
  #[0, 0, 0, 0, 0, -2, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, 0, 0, 0],
  #[0, 0, 0, 0, -2, 0, 0, 0, 0],
  #[0, 0, 0, 0, 2, 0, 0, 0, 0],
  #[0, 0, 0, -2, 0, 0, 0, 0, 0],
  #[0, 0, 0, 2, 0, 0, 0, 0, 0],
  #[0, 0, -2, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, 0, 0, 0, 0, 0, 0],
  #[0, -2, 0, 0, 0, 0, 0, 0, 0],
  #[0, 2, 0, 0, 0, 0, 0, 0, 0],
  #[-2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -2, -2, 0, -2, -2],
  #[0, 0, 0, 0, -2, -2, 0, -2, 2],
  #[0, 0, 0, 0, -2, -2, 0, 2, -2],
  #[0, 0, 0, 0, -2, -2, 0, 2, 2],
  #[0, 0, 0, 0, -2, 2, 0, -2, -2],
  #[0, 0, 0, 0, -2, 2, 0, -2, 2],
  #[0, 0, 0, 0, -2, 2, 0, 2, -2],
  #[0, 0, 0, 0, -2, 2, 0, 2, 2],
  #[0, 0, 0, 0, 2, -2, 0, -2, -2],
  #[0, 0, 0, 0, 2, -2, 0, -2, 2],
  #[0, 0, 0, 0, 2, -2, 0, 2, -2],
  #[0, 0, 0, 0, 2, -2, 0, 2, 2],
  #[0, 0, 0, 0, 2, 2, 0, -2, -2],
  #[0, 0, 0, 0, 2, 2, 0, -2, 2]]
  | 1 => #[#[0, 0, 0, 0, 2, 2, 0, 2, -2],
  #[0, 0, 0, 0, 2, 2, 0, 2, 2],
  #[0, 0, 0, -2, -2, 0, -2, -2, 0],
  #[0, 0, 0, -2, -2, 0, -2, 2, 0],
  #[0, 0, 0, -2, -2, 0, 2, -2, 0],
  #[0, 0, 0, -2, -2, 0, 2, 2, 0],
  #[0, 0, 0, -2, 2, 0, -2, -2, 0],
  #[0, 0, 0, -2, 2, 0, -2, 2, 0],
  #[0, 0, 0, -2, 2, 0, 2, -2, 0],
  #[0, 0, 0, -2, 2, 0, 2, 2, 0],
  #[0, 0, 0, 2, -2, 0, -2, -2, 0],
  #[0, 0, 0, 2, -2, 0, -2, 2, 0],
  #[0, 0, 0, 2, -2, 0, 2, -2, 0],
  #[0, 0, 0, 2, -2, 0, 2, 2, 0],
  #[0, 0, 0, 2, 2, 0, -2, -2, 0],
  #[0, 0, 0, 2, 2, 0, -2, 2, 0],
  #[0, 0, 0, 2, 2, 0, 2, -2, 0],
  #[0, 0, 0, 2, 2, 0, 2, 2, 0],
  #[0, 0, -2, 0, 0, 0, -2, -2, -2],
  #[0, 0, -2, 0, 0, 0, -2, -2, 2],
  #[0, 0, -2, 0, 0, 0, -2, 2, -2],
  #[0, 0, -2, 0, 0, 0, -2, 2, 2],
  #[0, 0, -2, 0, 0, 0, 2, -2, -2],
  #[0, 0, -2, 0, 0, 0, 2, -2, 2],
  #[0, 0, -2, 0, 0, 0, 2, 2, -2],
  #[0, 0, -2, 0, 0, 0, 2, 2, 2],
  #[0, 0, 2, 0, 0, 0, -2, -2, -2],
  #[0, 0, 2, 0, 0, 0, -2, -2, 2],
  #[0, 0, 2, 0, 0, 0, -2, 2, -2],
  #[0, 0, 2, 0, 0, 0, -2, 2, 2],
  #[0, 0, 2, 0, 0, 0, 2, -2, -2],
  #[0, 0, 2, 0, 0, 0, 2, -2, 2]]
  | 2 => #[#[0, 0, 2, 0, 0, 0, 2, 2, -2],
  #[0, 0, 2, 0, 0, 0, 2, 2, 2],
  #[0, 0, -2, -2, 0, -2, -2, 0, 0],
  #[0, 0, -2, -2, 0, -2, 2, 0, 0],
  #[0, 0, -2, -2, 0, 2, -2, 0, 0],
  #[0, 0, -2, -2, 0, 2, 2, 0, 0],
  #[0, 0, -2, 2, 0, -2, -2, 0, 0],
  #[0, 0, -2, 2, 0, -2, 2, 0, 0],
  #[0, 0, -2, 2, 0, 2, -2, 0, 0],
  #[0, 0, -2, 2, 0, 2, 2, 0, 0],
  #[0, 0, 2, -2, 0, -2, -2, 0, 0],
  #[0, 0, 2, -2, 0, -2, 2, 0, 0],
  #[0, 0, 2, -2, 0, 2, -2, 0, 0],
  #[0, 0, 2, -2, 0, 2, 2, 0, 0],
  #[0, 0, 2, 2, 0, -2, -2, 0, 0],
  #[0, 0, 2, 2, 0, -2, 2, 0, 0],
  #[0, 0, 2, 2, 0, 2, -2, 0, 0],
  #[0, 0, 2, 2, 0, 2, 2, 0, 0],
  #[0, 0, -2, -2, -2, 0, 0, 0, -2],
  #[0, 0, -2, -2, -2, 0, 0, 0, 2],
  #[0, 0, -2, -2, 2, 0, 0, 0, -2],
  #[0, 0, -2, -2, 2, 0, 0, 0, 2],
  #[0, 0, -2, 2, -2, 0, 0, 0, -2],
  #[0, 0, -2, 2, -2, 0, 0, 0, 2],
  #[0, 0, -2, 2, 2, 0, 0, 0, -2],
  #[0, 0, -2, 2, 2, 0, 0, 0, 2],
  #[0, 0, 2, -2, -2, 0, 0, 0, -2],
  #[0, 0, 2, -2, -2, 0, 0, 0, 2],
  #[0, 0, 2, -2, 2, 0, 0, 0, -2],
  #[0, 0, 2, -2, 2, 0, 0, 0, 2],
  #[0, 0, 2, 2, -2, 0, 0, 0, -2],
  #[0, 0, 2, 2, -2, 0, 0, 0, 2]]
  | 3 => #[#[0, 0, 2, 2, 2, 0, 0, 0, -2],
  #[0, 0, 2, 2, 2, 0, 0, 0, 2],
  #[0, -2, 0, 0, 0, -2, -2, -2, 0],
  #[0, -2, 0, 0, 0, -2, -2, 2, 0],
  #[0, -2, 0, 0, 0, -2, 2, -2, 0],
  #[0, -2, 0, 0, 0, -2, 2, 2, 0],
  #[0, -2, 0, 0, 0, 2, -2, -2, 0],
  #[0, -2, 0, 0, 0, 2, -2, 2, 0],
  #[0, -2, 0, 0, 0, 2, 2, -2, 0],
  #[0, -2, 0, 0, 0, 2, 2, 2, 0],
  #[0, 2, 0, 0, 0, -2, -2, -2, 0],
  #[0, 2, 0, 0, 0, -2, -2, 2, 0],
  #[0, 2, 0, 0, 0, -2, 2, -2, 0],
  #[0, 2, 0, 0, 0, -2, 2, 2, 0],
  #[0, 2, 0, 0, 0, 2, -2, -2, 0],
  #[0, 2, 0, 0, 0, 2, -2, 2, 0],
  #[0, 2, 0, 0, 0, 2, 2, -2, 0],
  #[0, 2, 0, 0, 0, 2, 2, 2, 0],
  #[0, -2, 0, 0, -2, 0, -2, 0, -2],
  #[0, -2, 0, 0, -2, 0, -2, 0, 2],
  #[0, -2, 0, 0, -2, 0, 2, 0, -2],
  #[0, -2, 0, 0, -2, 0, 2, 0, 2],
  #[0, -2, 0, 0, 2, 0, -2, 0, -2],
  #[0, -2, 0, 0, 2, 0, -2, 0, 2],
  #[0, -2, 0, 0, 2, 0, 2, 0, -2],
  #[0, -2, 0, 0, 2, 0, 2, 0, 2],
  #[0, 2, 0, 0, -2, 0, -2, 0, -2],
  #[0, 2, 0, 0, -2, 0, -2, 0, 2],
  #[0, 2, 0, 0, -2, 0, 2, 0, -2],
  #[0, 2, 0, 0, -2, 0, 2, 0, 2],
  #[0, 2, 0, 0, 2, 0, -2, 0, -2],
  #[0, 2, 0, 0, 2, 0, -2, 0, 2]]
  | 4 => #[#[0, 2, 0, 0, 2, 0, 2, 0, -2],
  #[0, 2, 0, 0, 2, 0, 2, 0, 2],
  #[0, -2, 0, -2, 0, -2, 0, 0, -2],
  #[0, -2, 0, -2, 0, -2, 0, 0, 2],
  #[0, -2, 0, -2, 0, 2, 0, 0, -2],
  #[0, -2, 0, -2, 0, 2, 0, 0, 2],
  #[0, -2, 0, 2, 0, -2, 0, 0, -2],
  #[0, -2, 0, 2, 0, -2, 0, 0, 2],
  #[0, -2, 0, 2, 0, 2, 0, 0, -2],
  #[0, -2, 0, 2, 0, 2, 0, 0, 2],
  #[0, 2, 0, -2, 0, -2, 0, 0, -2],
  #[0, 2, 0, -2, 0, -2, 0, 0, 2],
  #[0, 2, 0, -2, 0, 2, 0, 0, -2],
  #[0, 2, 0, -2, 0, 2, 0, 0, 2],
  #[0, 2, 0, 2, 0, -2, 0, 0, -2],
  #[0, 2, 0, 2, 0, -2, 0, 0, 2],
  #[0, 2, 0, 2, 0, 2, 0, 0, -2],
  #[0, 2, 0, 2, 0, 2, 0, 0, 2],
  #[0, -2, -2, 0, -2, -2, 0, 0, 0],
  #[0, -2, -2, 0, -2, 2, 0, 0, 0],
  #[0, -2, -2, 0, 2, -2, 0, 0, 0],
  #[0, -2, -2, 0, 2, 2, 0, 0, 0],
  #[0, -2, 2, 0, -2, -2, 0, 0, 0],
  #[0, -2, 2, 0, -2, 2, 0, 0, 0],
  #[0, -2, 2, 0, 2, -2, 0, 0, 0],
  #[0, -2, 2, 0, 2, 2, 0, 0, 0],
  #[0, 2, -2, 0, -2, -2, 0, 0, 0],
  #[0, 2, -2, 0, -2, 2, 0, 0, 0],
  #[0, 2, -2, 0, 2, -2, 0, 0, 0],
  #[0, 2, -2, 0, 2, 2, 0, 0, 0],
  #[0, 2, 2, 0, -2, -2, 0, 0, 0],
  #[0, 2, 2, 0, -2, 2, 0, 0, 0]]
  | 5 => #[#[0, 2, 2, 0, 2, -2, 0, 0, 0],
  #[0, 2, 2, 0, 2, 2, 0, 0, 0],
  #[0, -2, -2, -2, 0, 0, 0, -2, 0],
  #[0, -2, -2, -2, 0, 0, 0, 2, 0],
  #[0, -2, -2, 2, 0, 0, 0, -2, 0],
  #[0, -2, -2, 2, 0, 0, 0, 2, 0],
  #[0, -2, 2, -2, 0, 0, 0, -2, 0],
  #[0, -2, 2, -2, 0, 0, 0, 2, 0],
  #[0, -2, 2, 2, 0, 0, 0, -2, 0],
  #[0, -2, 2, 2, 0, 0, 0, 2, 0],
  #[0, 2, -2, -2, 0, 0, 0, -2, 0],
  #[0, 2, -2, -2, 0, 0, 0, 2, 0],
  #[0, 2, -2, 2, 0, 0, 0, -2, 0],
  #[0, 2, -2, 2, 0, 0, 0, 2, 0],
  #[0, 2, 2, -2, 0, 0, 0, -2, 0],
  #[0, 2, 2, -2, 0, 0, 0, 2, 0],
  #[0, 2, 2, 2, 0, 0, 0, -2, 0],
  #[0, 2, 2, 2, 0, 0, 0, 2, 0],
  #[-2, 0, 0, 0, -2, -2, -2, 0, 0],
  #[-2, 0, 0, 0, -2, -2, 2, 0, 0],
  #[-2, 0, 0, 0, -2, 2, -2, 0, 0],
  #[-2, 0, 0, 0, -2, 2, 2, 0, 0],
  #[-2, 0, 0, 0, 2, -2, -2, 0, 0],
  #[-2, 0, 0, 0, 2, -2, 2, 0, 0],
  #[-2, 0, 0, 0, 2, 2, -2, 0, 0],
  #[-2, 0, 0, 0, 2, 2, 2, 0, 0],
  #[2, 0, 0, 0, -2, -2, -2, 0, 0],
  #[2, 0, 0, 0, -2, -2, 2, 0, 0],
  #[2, 0, 0, 0, -2, 2, -2, 0, 0],
  #[2, 0, 0, 0, -2, 2, 2, 0, 0],
  #[2, 0, 0, 0, 2, -2, -2, 0, 0],
  #[2, 0, 0, 0, 2, -2, 2, 0, 0]]
  | 6 => #[#[2, 0, 0, 0, 2, 2, -2, 0, 0],
  #[2, 0, 0, 0, 2, 2, 2, 0, 0],
  #[-2, 0, 0, -2, 0, 0, -2, 0, -2],
  #[-2, 0, 0, -2, 0, 0, -2, 0, 2],
  #[-2, 0, 0, -2, 0, 0, 2, 0, -2],
  #[-2, 0, 0, -2, 0, 0, 2, 0, 2],
  #[-2, 0, 0, 2, 0, 0, -2, 0, -2],
  #[-2, 0, 0, 2, 0, 0, -2, 0, 2],
  #[-2, 0, 0, 2, 0, 0, 2, 0, -2],
  #[-2, 0, 0, 2, 0, 0, 2, 0, 2],
  #[2, 0, 0, -2, 0, 0, -2, 0, -2],
  #[2, 0, 0, -2, 0, 0, -2, 0, 2],
  #[2, 0, 0, -2, 0, 0, 2, 0, -2],
  #[2, 0, 0, -2, 0, 0, 2, 0, 2],
  #[2, 0, 0, 2, 0, 0, -2, 0, -2],
  #[2, 0, 0, 2, 0, 0, -2, 0, 2],
  #[2, 0, 0, 2, 0, 0, 2, 0, -2],
  #[2, 0, 0, 2, 0, 0, 2, 0, 2],
  #[-2, 0, 0, -2, 0, -2, 0, -2, 0],
  #[-2, 0, 0, -2, 0, -2, 0, 2, 0],
  #[-2, 0, 0, -2, 0, 2, 0, -2, 0],
  #[-2, 0, 0, -2, 0, 2, 0, 2, 0],
  #[-2, 0, 0, 2, 0, -2, 0, -2, 0],
  #[-2, 0, 0, 2, 0, -2, 0, 2, 0],
  #[-2, 0, 0, 2, 0, 2, 0, -2, 0],
  #[-2, 0, 0, 2, 0, 2, 0, 2, 0],
  #[2, 0, 0, -2, 0, -2, 0, -2, 0],
  #[2, 0, 0, -2, 0, -2, 0, 2, 0],
  #[2, 0, 0, -2, 0, 2, 0, -2, 0],
  #[2, 0, 0, -2, 0, 2, 0, 2, 0],
  #[2, 0, 0, 2, 0, -2, 0, -2, 0],
  #[2, 0, 0, 2, 0, -2, 0, 2, 0]]
  | 7 => #[#[2, 0, 0, 2, 0, 2, 0, -2, 0],
  #[2, 0, 0, 2, 0, 2, 0, 2, 0],
  #[-2, 0, -2, 0, 0, -2, 0, 0, -2],
  #[-2, 0, -2, 0, 0, -2, 0, 0, 2],
  #[-2, 0, -2, 0, 0, 2, 0, 0, -2],
  #[-2, 0, -2, 0, 0, 2, 0, 0, 2],
  #[-2, 0, 2, 0, 0, -2, 0, 0, -2],
  #[-2, 0, 2, 0, 0, -2, 0, 0, 2],
  #[-2, 0, 2, 0, 0, 2, 0, 0, -2],
  #[-2, 0, 2, 0, 0, 2, 0, 0, 2],
  #[2, 0, -2, 0, 0, -2, 0, 0, -2],
  #[2, 0, -2, 0, 0, -2, 0, 0, 2],
  #[2, 0, -2, 0, 0, 2, 0, 0, -2],
  #[2, 0, -2, 0, 0, 2, 0, 0, 2],
  #[2, 0, 2, 0, 0, -2, 0, 0, -2],
  #[2, 0, 2, 0, 0, -2, 0, 0, 2],
  #[2, 0, 2, 0, 0, 2, 0, 0, -2],
  #[2, 0, 2, 0, 0, 2, 0, 0, 2],
  #[-2, 0, -2, 0, -2, 0, 0, -2, 0],
  #[-2, 0, -2, 0, -2, 0, 0, 2, 0],
  #[-2, 0, -2, 0, 2, 0, 0, -2, 0],
  #[-2, 0, -2, 0, 2, 0, 0, 2, 0],
  #[-2, 0, 2, 0, -2, 0, 0, -2, 0],
  #[-2, 0, 2, 0, -2, 0, 0, 2, 0],
  #[-2, 0, 2, 0, 2, 0, 0, -2, 0],
  #[-2, 0, 2, 0, 2, 0, 0, 2, 0],
  #[2, 0, -2, 0, -2, 0, 0, -2, 0],
  #[2, 0, -2, 0, -2, 0, 0, 2, 0],
  #[2, 0, -2, 0, 2, 0, 0, -2, 0],
  #[2, 0, -2, 0, 2, 0, 0, 2, 0],
  #[2, 0, 2, 0, -2, 0, 0, -2, 0],
  #[2, 0, 2, 0, -2, 0, 0, 2, 0]]
  | 8 => #[#[2, 0, 2, 0, 2, 0, 0, -2, 0],
  #[2, 0, 2, 0, 2, 0, 0, 2, 0],
  #[-2, -2, 0, 0, 0, 0, 0, -2, -2],
  #[-2, -2, 0, 0, 0, 0, 0, -2, 2],
  #[-2, -2, 0, 0, 0, 0, 0, 2, -2],
  #[-2, -2, 0, 0, 0, 0, 0, 2, 2],
  #[-2, 2, 0, 0, 0, 0, 0, -2, -2],
  #[-2, 2, 0, 0, 0, 0, 0, -2, 2],
  #[-2, 2, 0, 0, 0, 0, 0, 2, -2],
  #[-2, 2, 0, 0, 0, 0, 0, 2, 2],
  #[2, -2, 0, 0, 0, 0, 0, -2, -2],
  #[2, -2, 0, 0, 0, 0, 0, -2, 2],
  #[2, -2, 0, 0, 0, 0, 0, 2, -2],
  #[2, -2, 0, 0, 0, 0, 0, 2, 2],
  #[2, 2, 0, 0, 0, 0, 0, -2, -2],
  #[2, 2, 0, 0, 0, 0, 0, -2, 2],
  #[2, 2, 0, 0, 0, 0, 0, 2, -2],
  #[2, 2, 0, 0, 0, 0, 0, 2, 2],
  #[-2, -2, 0, -2, -2, 0, 0, 0, 0],
  #[-2, -2, 0, -2, 2, 0, 0, 0, 0],
  #[-2, -2, 0, 2, -2, 0, 0, 0, 0],
  #[-2, -2, 0, 2, 2, 0, 0, 0, 0],
  #[-2, 2, 0, -2, -2, 0, 0, 0, 0],
  #[-2, 2, 0, -2, 2, 0, 0, 0, 0],
  #[-2, 2, 0, 2, -2, 0, 0, 0, 0],
  #[-2, 2, 0, 2, 2, 0, 0, 0, 0],
  #[2, -2, 0, -2, -2, 0, 0, 0, 0],
  #[2, -2, 0, -2, 2, 0, 0, 0, 0],
  #[2, -2, 0, 2, -2, 0, 0, 0, 0],
  #[2, -2, 0, 2, 2, 0, 0, 0, 0],
  #[2, 2, 0, -2, -2, 0, 0, 0, 0],
  #[2, 2, 0, -2, 2, 0, 0, 0, 0]]
  | 9 => #[#[2, 2, 0, 2, -2, 0, 0, 0, 0],
  #[2, 2, 0, 2, 2, 0, 0, 0, 0],
  #[-2, -2, -2, 0, 0, 0, -2, 0, 0],
  #[-2, -2, -2, 0, 0, 0, 2, 0, 0],
  #[-2, -2, 2, 0, 0, 0, -2, 0, 0],
  #[-2, -2, 2, 0, 0, 0, 2, 0, 0],
  #[-2, 2, -2, 0, 0, 0, -2, 0, 0],
  #[-2, 2, -2, 0, 0, 0, 2, 0, 0],
  #[-2, 2, 2, 0, 0, 0, -2, 0, 0],
  #[-2, 2, 2, 0, 0, 0, 2, 0, 0],
  #[2, -2, -2, 0, 0, 0, -2, 0, 0],
  #[2, -2, -2, 0, 0, 0, 2, 0, 0],
  #[2, -2, 2, 0, 0, 0, -2, 0, 0],
  #[2, -2, 2, 0, 0, 0, 2, 0, 0],
  #[2, 2, -2, 0, 0, 0, -2, 0, 0],
  #[2, 2, -2, 0, 0, 0, 2, 0, 0],
  #[2, 2, 2, 0, 0, 0, -2, 0, 0],
  #[2, 2, 2, 0, 0, 0, 2, 0, 0]]
  | _ => #[]

private def entry (i k : ℕ) : ℤ :=
  (((rows (i / 32))[i % 32]?).getD #[])[k]?.getD 0
private def weight (_ : ℕ) : ℤ := 1
private def dot (i j : ℕ) : ℤ :=
  weight 0 * entry i 0 * entry j 0 +
  weight 1 * entry i 1 * entry j 1 +
  weight 2 * entry i 2 * entry j 2 +
  weight 3 * entry i 3 * entry j 3 +
  weight 4 * entry i 4 * entry j 4 +
  weight 5 * entry i 5 * entry j 5 +
  weight 6 * entry i 6 * entry j 6 +
  weight 7 * entry i 7 * entry j 7 +
  weight 8 * entry i 8 * entry j 8

private theorem dot_symm (i j : ℕ) : dot i j = dot j i := by
  unfold dot
  ring

private def acceptable (i j : ℕ) : Prop :=
  dot i j ≤ 0 ∨ 4 * (dot i j) ^ 2 ≤ dot i i * dot j j

private def checkRow (i : ℕ) : Bool :=
  decide (0 < dot i i) && (List.range i).all (fun j =>
    decide (dot i j ≤ 0) || decide (4 * (dot i j) ^ 2 ≤ dot i i * dot j j))

private theorem row_of_block (start count i : ℕ)
    (h : (List.range count).all (fun k => checkRow (start + k)) = true)
    (hstart : start ≤ i) (hend : i < start + count) : checkRow i = true := by
  have hrow := List.all_eq_true.mp h (i - start) (List.mem_range.mpr (by omega))
  rwa [show start + (i - start) = i by omega] at hrow

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_000 :
    (List.range 12).all (fun k => checkRow (0 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_012 :
    (List.range 12).all (fun k => checkRow (12 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_024 :
    (List.range 12).all (fun k => checkRow (24 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_036 :
    (List.range 12).all (fun k => checkRow (36 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_048 :
    (List.range 12).all (fun k => checkRow (48 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_060 :
    (List.range 12).all (fun k => checkRow (60 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_072 :
    (List.range 12).all (fun k => checkRow (72 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_084 :
    (List.range 12).all (fun k => checkRow (84 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_096 :
    (List.range 12).all (fun k => checkRow (96 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_108 :
    (List.range 12).all (fun k => checkRow (108 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_120 :
    (List.range 12).all (fun k => checkRow (120 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_132 :
    (List.range 12).all (fun k => checkRow (132 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_144 :
    (List.range 12).all (fun k => checkRow (144 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_156 :
    (List.range 12).all (fun k => checkRow (156 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_168 :
    (List.range 12).all (fun k => checkRow (168 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_180 :
    (List.range 12).all (fun k => checkRow (180 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_192 :
    (List.range 12).all (fun k => checkRow (192 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_204 :
    (List.range 12).all (fun k => checkRow (204 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_216 :
    (List.range 12).all (fun k => checkRow (216 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_228 :
    (List.range 12).all (fun k => checkRow (228 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_240 :
    (List.range 12).all (fun k => checkRow (240 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_252 :
    (List.range 12).all (fun k => checkRow (252 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_264 :
    (List.range 12).all (fun k => checkRow (264 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_276 :
    (List.range 12).all (fun k => checkRow (276 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_288 :
    (List.range 12).all (fun k => checkRow (288 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_300 :
    (List.range 6).all (fun k => checkRow (300 + k)) = true := by decide +kernel

private theorem checked (i : ℕ) (hi : i < 306) : checkRow i = true := by
  by_cases h12 : i < 12
  · exact row_of_block 0 12 i checked_000 (by omega) (by omega)
  by_cases h24 : i < 24
  · exact row_of_block 12 12 i checked_012 (by omega) (by omega)
  by_cases h36 : i < 36
  · exact row_of_block 24 12 i checked_024 (by omega) (by omega)
  by_cases h48 : i < 48
  · exact row_of_block 36 12 i checked_036 (by omega) (by omega)
  by_cases h60 : i < 60
  · exact row_of_block 48 12 i checked_048 (by omega) (by omega)
  by_cases h72 : i < 72
  · exact row_of_block 60 12 i checked_060 (by omega) (by omega)
  by_cases h84 : i < 84
  · exact row_of_block 72 12 i checked_072 (by omega) (by omega)
  by_cases h96 : i < 96
  · exact row_of_block 84 12 i checked_084 (by omega) (by omega)
  by_cases h108 : i < 108
  · exact row_of_block 96 12 i checked_096 (by omega) (by omega)
  by_cases h120 : i < 120
  · exact row_of_block 108 12 i checked_108 (by omega) (by omega)
  by_cases h132 : i < 132
  · exact row_of_block 120 12 i checked_120 (by omega) (by omega)
  by_cases h144 : i < 144
  · exact row_of_block 132 12 i checked_132 (by omega) (by omega)
  by_cases h156 : i < 156
  · exact row_of_block 144 12 i checked_144 (by omega) (by omega)
  by_cases h168 : i < 168
  · exact row_of_block 156 12 i checked_156 (by omega) (by omega)
  by_cases h180 : i < 180
  · exact row_of_block 168 12 i checked_168 (by omega) (by omega)
  by_cases h192 : i < 192
  · exact row_of_block 180 12 i checked_180 (by omega) (by omega)
  by_cases h204 : i < 204
  · exact row_of_block 192 12 i checked_192 (by omega) (by omega)
  by_cases h216 : i < 216
  · exact row_of_block 204 12 i checked_204 (by omega) (by omega)
  by_cases h228 : i < 228
  · exact row_of_block 216 12 i checked_216 (by omega) (by omega)
  by_cases h240 : i < 240
  · exact row_of_block 228 12 i checked_228 (by omega) (by omega)
  by_cases h252 : i < 252
  · exact row_of_block 240 12 i checked_240 (by omega) (by omega)
  by_cases h264 : i < 264
  · exact row_of_block 252 12 i checked_252 (by omega) (by omega)
  by_cases h276 : i < 276
  · exact row_of_block 264 12 i checked_264 (by omega) (by omega)
  by_cases h288 : i < 288
  · exact row_of_block 276 12 i checked_276 (by omega) (by omega)
  by_cases h300 : i < 300
  · exact row_of_block 288 12 i checked_288 (by omega) (by omega)
  exact row_of_block 300 6 i checked_300 (by omega) (by omega)

private theorem dot_positive (i : Fin 306) : 0 < dot i i :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checked i i.isLt)).1

private theorem acceptable_of_lt {i j : Fin 306} (h : j.val < i.val) :
    acceptable i j := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked i i.isLt)).2
    j.val (List.mem_range.mpr h)
  rcases Bool.or_eq_true_iff.mp check with h₁ | h₂
  · exact Or.inl (of_decide_eq_true h₁)
  · exact Or.inr (of_decide_eq_true h₂)

private noncomputable def raw (i : Fin 306) (k : Fin 9) : ℝ :=
  (entry i k : ℝ) * Real.sqrt (weight k)

private theorem raw_inner (i j : Fin 306) :
    (∑ k : Fin 9, raw i k * raw j k) = (dot i j : ℝ) := by
  have hterm (k : Fin 9) : raw i k * raw j k =
      ((weight k * entry i k * entry j k : ℤ) : ℝ) := by
    have hw : 0 ≤ (weight k : ℝ) := by norm_num [weight]
    calc
      raw i k * raw j k =
          (Real.sqrt (weight k) * Real.sqrt (weight k)) * (entry i k : ℝ) * (entry j k : ℝ) := by
        unfold raw
        ring
      _ = _ := by
        rw [Real.mul_self_sqrt hw]
        push_cast <;> rfl
  simp_rw [hterm]
  rw [← Int.cast_sum]
  congr 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, dot]
  norm_num only [Nat.reduceAdd]
  ring

private noncomputable def point (i : Fin 306) (k : Fin 9) : ℝ :=
  raw i k / Real.sqrt (dot i i)

private theorem point_inner (i j : Fin 306) :
    (∑ k : Fin 9, point i k * point j k) =
      (dot i j : ℝ) / (Real.sqrt (dot i i) * Real.sqrt (dot j j)) := by
  simp_rw [point, div_mul_div_comm, div_eq_mul_inv]
  rw [← Finset.sum_mul, raw_inner]

theorem target_bound : target_pred (306) := by
  refine ⟨306, point, le_rfl, ?_, ?_⟩
  · intro i
    have hi : (0 : ℝ) < dot i i := by exact_mod_cast dot_positive i
    simp_rw [pow_two]
    rw [point_inner, Real.mul_self_sqrt hi.le, div_self hi.ne']
  · intro i j hne
    have hi : (0 : ℝ) < dot i i := by exact_mod_cast dot_positive i
    have hj : (0 : ℝ) < dot j j := by exact_mod_cast dot_positive j
    have hden : 0 < Real.sqrt (dot i i) * Real.sqrt (dot j j) :=
      mul_pos (Real.sqrt_pos.2 hi) (Real.sqrt_pos.2 hj)
    rw [point_inner, div_le_iff₀ hden]
    have hacc : acceptable i j := by
      rcases lt_or_gt_of_ne (fun h : i.val = j.val => hne (Fin.ext h)) with h | h
      · simpa only [acceptable, dot_symm j i, mul_comm (dot j j)] using acceptable_of_lt h
      · exact acceptable_of_lt h
    rcases hacc with hnonpos | hquad
    · have hreal : (dot i j : ℝ) ≤ 0 := by exact_mod_cast hnonpos
      linarith
    · have hreal : 4 * (dot i j : ℝ) ^ 2 ≤ (dot i i : ℝ) * (dot j j : ℝ) := by
        exact_mod_cast hquad
      have hsq : (Real.sqrt (dot i i) * Real.sqrt (dot j j)) ^ 2 =
          (dot i i : ℝ) * (dot j j : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hi.le, Real.sq_sqrt hj.le]
      by_contra! hbad
      have hp := mul_pos (sub_pos.mpr hbad)
        (show 0 < (dot i j : ℝ) + 1 / 2 * (Real.sqrt (dot i i) * Real.sqrt (dot j j)) by linarith)
      nlinarith

end SharpBounds

#print axioms SharpBounds.target_bound
