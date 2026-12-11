import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_10 ≥ C`:
    existence of `M` unit vectors in `ℝ^10` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 10 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 10, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 10, v i k * v j k) ≤ (1 : ℝ) / 2)

end SharpBounds

namespace SharpBounds

set_option maxHeartbeats 3200000 in
/-- Ganzhinov's dimension-ten configuration (arXiv:2207.08266), using coordinates from spherical-codes.org/data/10/510. -/
private def rows : ℕ → Array (Array ℤ)
  | 0 => #[#[-12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-6, -6, -3, 0, -3, 0, 0, 3, 0, 3],
  #[-6, -6, -3, 0, 3, 0, 0, 3, 0, -3],
  #[-6, -6, 3, 0, -3, 0, 0, -3, 0, 3],
  #[-6, -6, 3, 0, 3, 0, 0, -3, 0, -3],
  #[-6, -3, -3, -6, 0, 0, -3, -3, 0, 0],
  #[-6, -3, -3, 6, 0, 0, -3, -3, 0, 0],
  #[-6, -3, 0, -3, -6, 0, 3, 0, 3, 0],
  #[-6, -3, 0, -3, 6, 0, 3, 0, 3, 0],
  #[-6, -3, 0, 3, -6, 0, 3, 0, -3, 0],
  #[-6, -3, 0, 3, 6, 0, 3, 0, -3, 0],
  #[-6, -3, 3, -6, 0, 0, -3, 3, 0, 0],
  #[-6, -3, 3, 6, 0, 0, -3, 3, 0, 0],
  #[-6, 0, -6, -3, -3, 0, 0, 0, -3, -3],
  #[-6, 0, -6, -3, 3, 0, 0, 0, -3, 3],
  #[-6, 0, -6, 3, -3, 0, 0, 0, 3, -3],
  #[-6, 0, -6, 3, 3, 0, 0, 0, 3, 3],
  #[-6, 0, 0, 0, 0, -6, 0, 0, 0, 0],
  #[-6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  #[-6, 0, 6, -3, -3, 0, 0, 0, -3, -3],
  #[-6, 0, 6, -3, 3, 0, 0, 0, -3, 3],
  #[-6, 0, 6, 3, -3, 0, 0, 0, 3, -3],
  #[-6, 0, 6, 3, 3, 0, 0, 0, 3, 3],
  #[-6, 3, -3, -6, 0, 0, 3, -3, 0, 0],
  #[-6, 3, -3, 6, 0, 0, 3, -3, 0, 0],
  #[-6, 3, 0, -3, -6, 0, -3, 0, 3, 0],
  #[-6, 3, 0, -3, 6, 0, -3, 0, 3, 0],
  #[-6, 3, 0, 3, -6, 0, -3, 0, -3, 0],
  #[-6, 3, 0, 3, 6, 0, -3, 0, -3, 0],
  #[-6, 3, 3, -6, 0, 0, 3, 3, 0, 0],
  #[-6, 3, 3, 6, 0, 0, 3, 3, 0, 0],
  #[-6, 6, -3, 0, -3, 0, 0, 3, 0, 3]]
  | 1 => #[#[-6, 6, -3, 0, 3, 0, 0, 3, 0, -3],
  #[-6, 6, 3, 0, -3, 0, 0, -3, 0, 3],
  #[-6, 6, 3, 0, 3, 0, 0, -3, 0, -3],
  #[-3, -6, -6, -3, 0, 3, 0, 0, 3, 0],
  #[-3, -6, -6, 3, 0, 3, 0, 0, -3, 0],
  #[-3, -6, 0, -6, -3, -3, 0, 0, 0, -3],
  #[-3, -6, 0, -6, 3, -3, 0, 0, 0, 3],
  #[-3, -6, 0, 6, -3, -3, 0, 0, 0, -3],
  #[-3, -6, 0, 6, 3, -3, 0, 0, 0, 3],
  #[-3, -6, 6, -3, 0, 3, 0, 0, 3, 0],
  #[-3, -6, 6, 3, 0, 3, 0, 0, -3, 0],
  #[-3, -3, -6, 0, -6, -3, -3, 0, 0, 0],
  #[-3, -3, -6, 0, 6, -3, -3, 0, 0, 0],
  #[-3, -3, -3, -3, 0, -3, 3, 3, -3, 0],
  #[-3, -3, -3, 0, -3, 3, 3, -3, 0, -3],
  #[-3, -3, -3, 0, 3, 3, 3, -3, 0, 3],
  #[-3, -3, -3, 3, 0, -3, 3, 3, 3, 0],
  #[-3, -3, 0, -3, -3, 3, -3, 0, -3, 3],
  #[-3, -3, 0, -3, 3, 3, -3, 0, -3, -3],
  #[-3, -3, 0, 3, -3, 3, -3, 0, 3, 3],
  #[-3, -3, 0, 3, 3, 3, -3, 0, 3, -3],
  #[-3, -3, 3, -3, 0, -3, 3, -3, -3, 0],
  #[-3, -3, 3, 0, -3, 3, 3, 3, 0, -3],
  #[-3, -3, 3, 0, 3, 3, 3, 3, 0, 3],
  #[-3, -3, 3, 3, 0, -3, 3, -3, 3, 0],
  #[-3, -3, 6, 0, -6, -3, -3, 0, 0, 0],
  #[-3, -3, 6, 0, 6, -3, -3, 0, 0, 0],
  #[-3, 0, -3, -6, -6, 3, 0, 3, 0, 0],
  #[-3, 0, -3, -6, 6, 3, 0, 3, 0, 0],
  #[-3, 0, -3, -3, -3, -3, 0, -3, 3, 3],
  #[-3, 0, -3, -3, 3, -3, 0, -3, 3, -3],
  #[-3, 0, -3, 3, -3, -3, 0, -3, -3, 3]]
  | 2 => #[#[-3, 0, -3, 3, 3, -3, 0, -3, -3, -3],
  #[-3, 0, -3, 6, -6, 3, 0, 3, 0, 0],
  #[-3, 0, -3, 6, 6, 3, 0, 3, 0, 0],
  #[-3, 0, 3, -6, -6, 3, 0, -3, 0, 0],
  #[-3, 0, 3, -6, 6, 3, 0, -3, 0, 0],
  #[-3, 0, 3, -3, -3, -3, 0, 3, 3, 3],
  #[-3, 0, 3, -3, 3, -3, 0, 3, 3, -3],
  #[-3, 0, 3, 3, -3, -3, 0, 3, -3, 3],
  #[-3, 0, 3, 3, 3, -3, 0, 3, -3, -3],
  #[-3, 0, 3, 6, -6, 3, 0, -3, 0, 0],
  #[-3, 0, 3, 6, 6, 3, 0, -3, 0, 0],
  #[-3, 3, -6, 0, -6, -3, 3, 0, 0, 0],
  #[-3, 3, -6, 0, 6, -3, 3, 0, 0, 0],
  #[-3, 3, -3, -3, 0, -3, -3, 3, -3, 0],
  #[-3, 3, -3, 0, -3, 3, -3, -3, 0, -3],
  #[-3, 3, -3, 0, 3, 3, -3, -3, 0, 3],
  #[-3, 3, -3, 3, 0, -3, -3, 3, 3, 0],
  #[-3, 3, 0, -3, -3, 3, 3, 0, -3, 3],
  #[-3, 3, 0, -3, 3, 3, 3, 0, -3, -3],
  #[-3, 3, 0, 3, -3, 3, 3, 0, 3, 3],
  #[-3, 3, 0, 3, 3, 3, 3, 0, 3, -3],
  #[-3, 3, 3, -3, 0, -3, -3, -3, -3, 0],
  #[-3, 3, 3, 0, -3, 3, -3, 3, 0, -3],
  #[-3, 3, 3, 0, 3, 3, -3, 3, 0, 3],
  #[-3, 3, 3, 3, 0, -3, -3, -3, 3, 0],
  #[-3, 3, 6, 0, -6, -3, 3, 0, 0, 0],
  #[-3, 3, 6, 0, 6, -3, 3, 0, 0, 0],
  #[-3, 6, -6, -3, 0, 3, 0, 0, 3, 0],
  #[-3, 6, -6, 3, 0, 3, 0, 0, -3, 0],
  #[-3, 6, 0, -6, -3, -3, 0, 0, 0, -3],
  #[-3, 6, 0, -6, 3, -3, 0, 0, 0, 3],
  #[-3, 6, 0, 6, -3, -3, 0, 0, 0, -3]]
  | 3 => #[#[-3, 6, 0, 6, 3, -3, 0, 0, 0, 3],
  #[-3, 6, 6, -3, 0, 3, 0, 0, 3, 0],
  #[-3, 6, 6, 3, 0, 3, 0, 0, -3, 0],
  #[0, -12, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, -6, -3, -3, -6, 0, 0, -3, -3, 0],
  #[0, -6, -3, -3, 6, 0, 0, -3, -3, 0],
  #[0, -6, -3, 3, -6, 0, 0, -3, 3, 0],
  #[0, -6, -3, 3, 6, 0, 0, -3, 3, 0],
  #[0, -6, 0, 0, 0, 0, -6, 0, 0, 0],
  #[0, -6, 0, 0, 0, 0, 6, 0, 0, 0],
  #[0, -6, 3, -3, -6, 0, 0, 3, -3, 0],
  #[0, -6, 3, -3, 6, 0, 0, 3, -3, 0],
  #[0, -6, 3, 3, -6, 0, 0, 3, 3, 0],
  #[0, -6, 3, 3, 6, 0, 0, 3, 3, 0],
  #[0, -3, -6, -6, -3, 0, 3, 0, 0, 3],
  #[0, -3, -6, -6, 3, 0, 3, 0, 0, -3],
  #[0, -3, -6, 6, -3, 0, 3, 0, 0, 3],
  #[0, -3, -6, 6, 3, 0, 3, 0, 0, -3],
  #[0, -3, -3, -3, -3, 0, -3, 3, 3, -3],
  #[0, -3, -3, -3, 3, 0, -3, 3, 3, 3],
  #[0, -3, -3, 3, -3, 0, -3, 3, -3, -3],
  #[0, -3, -3, 3, 3, 0, -3, 3, -3, 3],
  #[0, -3, 3, -3, -3, 0, -3, -3, 3, -3],
  #[0, -3, 3, -3, 3, 0, -3, -3, 3, 3],
  #[0, -3, 3, 3, -3, 0, -3, -3, -3, -3],
  #[0, -3, 3, 3, 3, 0, -3, -3, -3, 3],
  #[0, -3, 6, -6, -3, 0, 3, 0, 0, 3],
  #[0, -3, 6, -6, 3, 0, 3, 0, 0, -3],
  #[0, -3, 6, 6, -3, 0, 3, 0, 0, 3],
  #[0, -3, 6, 6, 3, 0, 3, 0, 0, -3],
  #[0, 0, -12, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, -6, 0, 0, 0, 0, -6, 0, 0]]
  | 4 => #[#[0, 0, -6, 0, 0, 0, 0, 6, 0, 0],
  #[0, 0, 0, -12, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -6, 0, 0, 0, 0, -6, 0],
  #[0, 0, 0, -6, 0, 0, 0, 0, 6, 0],
  #[0, 0, 0, 0, -12, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -6, 0, 0, 0, 0, -6],
  #[0, 0, 0, 0, -6, 0, 0, 0, 0, 6],
  #[0, 0, 0, 0, 6, 0, 0, 0, 0, -6],
  #[0, 0, 0, 0, 6, 0, 0, 0, 0, 6],
  #[0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
  #[0, 0, 0, 6, 0, 0, 0, 0, -6, 0],
  #[0, 0, 0, 6, 0, 0, 0, 0, 6, 0],
  #[0, 0, 0, 12, 0, 0, 0, 0, 0, 0],
  #[0, 0, 6, 0, 0, 0, 0, -6, 0, 0],
  #[0, 0, 6, 0, 0, 0, 0, 6, 0, 0],
  #[0, 0, 12, 0, 0, 0, 0, 0, 0, 0],
  #[0, 3, -6, -6, -3, 0, -3, 0, 0, 3],
  #[0, 3, -6, -6, 3, 0, -3, 0, 0, -3],
  #[0, 3, -6, 6, -3, 0, -3, 0, 0, 3],
  #[0, 3, -6, 6, 3, 0, -3, 0, 0, -3],
  #[0, 3, -3, -3, -3, 0, 3, 3, 3, -3],
  #[0, 3, -3, -3, 3, 0, 3, 3, 3, 3],
  #[0, 3, -3, 3, -3, 0, 3, 3, -3, -3],
  #[0, 3, -3, 3, 3, 0, 3, 3, -3, 3],
  #[0, 3, 3, -3, -3, 0, 3, -3, 3, -3],
  #[0, 3, 3, -3, 3, 0, 3, -3, 3, 3],
  #[0, 3, 3, 3, -3, 0, 3, -3, -3, -3],
  #[0, 3, 3, 3, 3, 0, 3, -3, -3, 3],
  #[0, 3, 6, -6, -3, 0, -3, 0, 0, 3],
  #[0, 3, 6, -6, 3, 0, -3, 0, 0, -3],
  #[0, 3, 6, 6, -3, 0, -3, 0, 0, 3],
  #[0, 3, 6, 6, 3, 0, -3, 0, 0, -3]]
  | 5 => #[#[0, 6, -3, -3, -6, 0, 0, -3, -3, 0],
  #[0, 6, -3, -3, 6, 0, 0, -3, -3, 0],
  #[0, 6, -3, 3, -6, 0, 0, -3, 3, 0],
  #[0, 6, -3, 3, 6, 0, 0, -3, 3, 0],
  #[0, 6, 0, 0, 0, 0, -6, 0, 0, 0],
  #[0, 6, 0, 0, 0, 0, 6, 0, 0, 0],
  #[0, 6, 3, -3, -6, 0, 0, 3, -3, 0],
  #[0, 6, 3, -3, 6, 0, 0, 3, -3, 0],
  #[0, 6, 3, 3, -6, 0, 0, 3, 3, 0],
  #[0, 6, 3, 3, 6, 0, 0, 3, 3, 0],
  #[0, 12, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, -6, -6, -3, 0, -3, 0, 0, 3, 0],
  #[3, -6, -6, 3, 0, -3, 0, 0, -3, 0],
  #[3, -6, 0, -6, -3, 3, 0, 0, 0, -3],
  #[3, -6, 0, -6, 3, 3, 0, 0, 0, 3],
  #[3, -6, 0, 6, -3, 3, 0, 0, 0, -3],
  #[3, -6, 0, 6, 3, 3, 0, 0, 0, 3],
  #[3, -6, 6, -3, 0, -3, 0, 0, 3, 0],
  #[3, -6, 6, 3, 0, -3, 0, 0, -3, 0],
  #[3, -3, -6, 0, -6, 3, -3, 0, 0, 0],
  #[3, -3, -6, 0, 6, 3, -3, 0, 0, 0],
  #[3, -3, -3, -3, 0, 3, 3, 3, -3, 0],
  #[3, -3, -3, 0, -3, -3, 3, -3, 0, -3],
  #[3, -3, -3, 0, 3, -3, 3, -3, 0, 3],
  #[3, -3, -3, 3, 0, 3, 3, 3, 3, 0],
  #[3, -3, 0, -3, -3, -3, -3, 0, -3, 3],
  #[3, -3, 0, -3, 3, -3, -3, 0, -3, -3],
  #[3, -3, 0, 3, -3, -3, -3, 0, 3, 3],
  #[3, -3, 0, 3, 3, -3, -3, 0, 3, -3],
  #[3, -3, 3, -3, 0, 3, 3, -3, -3, 0],
  #[3, -3, 3, 0, -3, -3, 3, 3, 0, -3],
  #[3, -3, 3, 0, 3, -3, 3, 3, 0, 3]]
  | 6 => #[#[3, -3, 3, 3, 0, 3, 3, -3, 3, 0],
  #[3, -3, 6, 0, -6, 3, -3, 0, 0, 0],
  #[3, -3, 6, 0, 6, 3, -3, 0, 0, 0],
  #[3, 0, -3, -6, -6, -3, 0, 3, 0, 0],
  #[3, 0, -3, -6, 6, -3, 0, 3, 0, 0],
  #[3, 0, -3, -3, -3, 3, 0, -3, 3, 3],
  #[3, 0, -3, -3, 3, 3, 0, -3, 3, -3],
  #[3, 0, -3, 3, -3, 3, 0, -3, -3, 3],
  #[3, 0, -3, 3, 3, 3, 0, -3, -3, -3],
  #[3, 0, -3, 6, -6, -3, 0, 3, 0, 0],
  #[3, 0, -3, 6, 6, -3, 0, 3, 0, 0],
  #[3, 0, 3, -6, -6, -3, 0, -3, 0, 0],
  #[3, 0, 3, -6, 6, -3, 0, -3, 0, 0],
  #[3, 0, 3, -3, -3, 3, 0, 3, 3, 3],
  #[3, 0, 3, -3, 3, 3, 0, 3, 3, -3],
  #[3, 0, 3, 3, -3, 3, 0, 3, -3, 3],
  #[3, 0, 3, 3, 3, 3, 0, 3, -3, -3],
  #[3, 0, 3, 6, -6, -3, 0, -3, 0, 0],
  #[3, 0, 3, 6, 6, -3, 0, -3, 0, 0],
  #[3, 3, -6, 0, -6, 3, 3, 0, 0, 0],
  #[3, 3, -6, 0, 6, 3, 3, 0, 0, 0],
  #[3, 3, -3, -3, 0, 3, -3, 3, -3, 0],
  #[3, 3, -3, 0, -3, -3, -3, -3, 0, -3],
  #[3, 3, -3, 0, 3, -3, -3, -3, 0, 3],
  #[3, 3, -3, 3, 0, 3, -3, 3, 3, 0],
  #[3, 3, 0, -3, -3, -3, 3, 0, -3, 3],
  #[3, 3, 0, -3, 3, -3, 3, 0, -3, -3],
  #[3, 3, 0, 3, -3, -3, 3, 0, 3, 3],
  #[3, 3, 0, 3, 3, -3, 3, 0, 3, -3],
  #[3, 3, 3, -3, 0, 3, -3, -3, -3, 0],
  #[3, 3, 3, 0, -3, -3, -3, 3, 0, -3],
  #[3, 3, 3, 0, 3, -3, -3, 3, 0, 3]]
  | 7 => #[#[3, 3, 3, 3, 0, 3, -3, -3, 3, 0],
  #[3, 3, 6, 0, -6, 3, 3, 0, 0, 0],
  #[3, 3, 6, 0, 6, 3, 3, 0, 0, 0],
  #[3, 6, -6, -3, 0, -3, 0, 0, 3, 0],
  #[3, 6, -6, 3, 0, -3, 0, 0, -3, 0],
  #[3, 6, 0, -6, -3, 3, 0, 0, 0, -3],
  #[3, 6, 0, -6, 3, 3, 0, 0, 0, 3],
  #[3, 6, 0, 6, -3, 3, 0, 0, 0, -3],
  #[3, 6, 0, 6, 3, 3, 0, 0, 0, 3],
  #[3, 6, 6, -3, 0, -3, 0, 0, 3, 0],
  #[3, 6, 6, 3, 0, -3, 0, 0, -3, 0],
  #[6, -6, -3, 0, -3, 0, 0, 3, 0, 3],
  #[6, -6, -3, 0, 3, 0, 0, 3, 0, -3],
  #[6, -6, 3, 0, -3, 0, 0, -3, 0, 3],
  #[6, -6, 3, 0, 3, 0, 0, -3, 0, -3],
  #[6, -3, -3, -6, 0, 0, -3, -3, 0, 0],
  #[6, -3, -3, 6, 0, 0, -3, -3, 0, 0],
  #[6, -3, 0, -3, -6, 0, 3, 0, 3, 0],
  #[6, -3, 0, -3, 6, 0, 3, 0, 3, 0],
  #[6, -3, 0, 3, -6, 0, 3, 0, -3, 0],
  #[6, -3, 0, 3, 6, 0, 3, 0, -3, 0],
  #[6, -3, 3, -6, 0, 0, -3, 3, 0, 0],
  #[6, -3, 3, 6, 0, 0, -3, 3, 0, 0],
  #[6, 0, -6, -3, -3, 0, 0, 0, -3, -3],
  #[6, 0, -6, -3, 3, 0, 0, 0, -3, 3],
  #[6, 0, -6, 3, -3, 0, 0, 0, 3, -3],
  #[6, 0, -6, 3, 3, 0, 0, 0, 3, 3],
  #[6, 0, 0, 0, 0, -6, 0, 0, 0, 0],
  #[6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  #[6, 0, 6, -3, -3, 0, 0, 0, -3, -3],
  #[6, 0, 6, -3, 3, 0, 0, 0, -3, 3],
  #[6, 0, 6, 3, -3, 0, 0, 0, 3, -3]]
  | 8 => #[#[6, 0, 6, 3, 3, 0, 0, 0, 3, 3],
  #[6, 3, -3, -6, 0, 0, 3, -3, 0, 0],
  #[6, 3, -3, 6, 0, 0, 3, -3, 0, 0],
  #[6, 3, 0, -3, -6, 0, -3, 0, 3, 0],
  #[6, 3, 0, -3, 6, 0, -3, 0, 3, 0],
  #[6, 3, 0, 3, -6, 0, -3, 0, -3, 0],
  #[6, 3, 0, 3, 6, 0, -3, 0, -3, 0],
  #[6, 3, 3, -6, 0, 0, 3, 3, 0, 0],
  #[6, 3, 3, 6, 0, 0, 3, 3, 0, 0],
  #[6, 6, -3, 0, -3, 0, 0, 3, 0, 3],
  #[6, 6, -3, 0, 3, 0, 0, 3, 0, -3],
  #[6, 6, 3, 0, -3, 0, 0, -3, 0, 3],
  #[6, 6, 3, 0, 3, 0, 0, -3, 0, -3],
  #[12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-6, -6, -6, 0, 0, -2, 2, -2, 0, 0],
  #[-6, -6, 0, -6, 0, 2, 2, 0, -2, 0],
  #[-6, -6, 0, 0, -6, 2, -2, 0, 0, -2],
  #[-6, -6, 0, 0, 0, -2, -2, 0, -4, 0],
  #[-6, -6, 0, 0, 0, -2, -2, 0, 4, 0],
  #[-6, -6, 0, 0, 6, 2, -2, 0, 0, 2],
  #[-6, -6, 0, 6, 0, 2, 2, 0, 2, 0],
  #[-6, -6, 6, 0, 0, -2, 2, 2, 0, 0],
  #[-6, 0, -6, -6, 0, -2, 0, 2, 2, 0],
  #[-6, 0, -6, 0, -6, 2, 0, -2, 0, 2],
  #[-6, 0, -6, 0, 0, 2, -4, 2, 0, 0],
  #[-6, 0, -6, 0, 0, 2, 4, 2, 0, 0],
  #[-6, 0, -6, 0, 6, 2, 0, -2, 0, -2],
  #[-6, 0, -6, 6, 0, -2, 0, 2, -2, 0],
  #[-6, 0, 0, -6, -6, -2, 0, 0, -2, 2],
  #[-6, 0, 0, -6, 0, 2, 0, 0, 2, -4],
  #[-6, 0, 0, -6, 0, 2, 0, 0, 2, 4],
  #[-6, 0, 0, -6, 6, -2, 0, 0, -2, -2]]
  | 9 => #[#[-6, 0, 0, 0, -6, -2, 0, -4, 0, -2],
  #[-6, 0, 0, 0, -6, -2, 0, 4, 0, -2],
  #[-6, 0, 0, 0, 0, -2, -4, 0, 0, -4],
  #[-6, 0, 0, 0, 0, -2, -4, 0, 0, 4],
  #[-6, 0, 0, 0, 0, -2, 4, 0, 0, -4],
  #[-6, 0, 0, 0, 0, -2, 4, 0, 0, 4],
  #[-6, 0, 0, 0, 0, 2, 0, -4, -4, 0],
  #[-6, 0, 0, 0, 0, 2, 0, -4, 4, 0],
  #[-6, 0, 0, 0, 0, 2, 0, 4, -4, 0],
  #[-6, 0, 0, 0, 0, 2, 0, 4, 4, 0],
  #[-6, 0, 0, 0, 6, -2, 0, -4, 0, 2],
  #[-6, 0, 0, 0, 6, -2, 0, 4, 0, 2],
  #[-6, 0, 0, 6, -6, -2, 0, 0, 2, 2],
  #[-6, 0, 0, 6, 0, 2, 0, 0, -2, -4],
  #[-6, 0, 0, 6, 0, 2, 0, 0, -2, 4],
  #[-6, 0, 0, 6, 6, -2, 0, 0, 2, -2],
  #[-6, 0, 6, -6, 0, -2, 0, -2, 2, 0],
  #[-6, 0, 6, 0, -6, 2, 0, 2, 0, 2],
  #[-6, 0, 6, 0, 0, 2, -4, -2, 0, 0],
  #[-6, 0, 6, 0, 0, 2, 4, -2, 0, 0],
  #[-6, 0, 6, 0, 6, 2, 0, 2, 0, -2],
  #[-6, 0, 6, 6, 0, -2, 0, -2, -2, 0],
  #[-6, 6, -6, 0, 0, -2, -2, -2, 0, 0],
  #[-6, 6, 0, -6, 0, 2, -2, 0, -2, 0],
  #[-6, 6, 0, 0, -6, 2, 2, 0, 0, -2],
  #[-6, 6, 0, 0, 0, -2, 2, 0, -4, 0],
  #[-6, 6, 0, 0, 0, -2, 2, 0, 4, 0],
  #[-6, 6, 0, 0, 6, 2, 2, 0, 0, 2],
  #[-6, 6, 0, 6, 0, 2, -2, 0, 2, 0],
  #[-6, 6, 6, 0, 0, -2, -2, 2, 0, 0],
  #[0, -6, -6, -6, 0, 0, -2, 2, -2, 0],
  #[0, -6, -6, 0, -6, 0, 2, 2, 0, -2]]
  | 10 => #[#[0, -6, -6, 0, 0, 0, -2, -2, 0, -4],
  #[0, -6, -6, 0, 0, 0, -2, -2, 0, 4],
  #[0, -6, -6, 0, 6, 0, 2, 2, 0, 2],
  #[0, -6, -6, 6, 0, 0, -2, 2, 2, 0],
  #[0, -6, 0, -6, -6, 0, -2, 0, 2, 2],
  #[0, -6, 0, -6, 0, 0, 2, -4, 2, 0],
  #[0, -6, 0, -6, 0, 0, 2, 4, 2, 0],
  #[0, -6, 0, -6, 6, 0, -2, 0, 2, -2],
  #[0, -6, 0, 0, -6, -4, 2, 0, 0, 2],
  #[0, -6, 0, 0, -6, 4, 2, 0, 0, 2],
  #[0, -6, 0, 0, 0, -4, -2, -4, 0, 0],
  #[0, -6, 0, 0, 0, -4, -2, 4, 0, 0],
  #[0, -6, 0, 0, 0, 0, 2, 0, -4, -4],
  #[0, -6, 0, 0, 0, 0, 2, 0, -4, 4],
  #[0, -6, 0, 0, 0, 0, 2, 0, 4, -4],
  #[0, -6, 0, 0, 0, 0, 2, 0, 4, 4],
  #[0, -6, 0, 0, 0, 4, -2, -4, 0, 0],
  #[0, -6, 0, 0, 0, 4, -2, 4, 0, 0],
  #[0, -6, 0, 0, 6, -4, 2, 0, 0, -2],
  #[0, -6, 0, 0, 6, 4, 2, 0, 0, -2],
  #[0, -6, 0, 6, -6, 0, -2, 0, -2, 2],
  #[0, -6, 0, 6, 0, 0, 2, -4, -2, 0],
  #[0, -6, 0, 6, 0, 0, 2, 4, -2, 0],
  #[0, -6, 0, 6, 6, 0, -2, 0, -2, -2],
  #[0, -6, 6, -6, 0, 0, -2, -2, -2, 0],
  #[0, -6, 6, 0, -6, 0, 2, -2, 0, -2],
  #[0, -6, 6, 0, 0, 0, -2, 2, 0, -4],
  #[0, -6, 6, 0, 0, 0, -2, 2, 0, 4],
  #[0, -6, 6, 0, 6, 0, 2, -2, 0, 2],
  #[0, -6, 6, 6, 0, 0, -2, -2, 2, 0],
  #[0, 0, -6, -6, -6, 0, 0, -2, 2, -2],
  #[0, 0, -6, -6, 0, -4, 0, -2, -2, 0]]
  | 11 => #[#[0, 0, -6, -6, 0, 4, 0, -2, -2, 0],
  #[0, 0, -6, -6, 6, 0, 0, -2, 2, 2],
  #[0, 0, -6, 0, -6, 0, 0, 2, -4, 2],
  #[0, 0, -6, 0, -6, 0, 0, 2, 4, 2],
  #[0, 0, -6, 0, 0, -4, 0, 2, 0, -4],
  #[0, 0, -6, 0, 0, -4, 0, 2, 0, 4],
  #[0, 0, -6, 0, 0, 0, -4, -2, -4, 0],
  #[0, 0, -6, 0, 0, 0, -4, -2, 4, 0],
  #[0, 0, -6, 0, 0, 0, 4, -2, -4, 0],
  #[0, 0, -6, 0, 0, 0, 4, -2, 4, 0],
  #[0, 0, -6, 0, 0, 4, 0, 2, 0, -4],
  #[0, 0, -6, 0, 0, 4, 0, 2, 0, 4],
  #[0, 0, -6, 0, 6, 0, 0, 2, -4, -2],
  #[0, 0, -6, 0, 6, 0, 0, 2, 4, -2],
  #[0, 0, -6, 6, -6, 0, 0, -2, -2, -2],
  #[0, 0, -6, 6, 0, -4, 0, -2, 2, 0],
  #[0, 0, -6, 6, 0, 4, 0, -2, 2, 0],
  #[0, 0, -6, 6, 6, 0, 0, -2, -2, 2],
  #[0, 0, 0, -6, -6, 0, -4, 0, -2, -2],
  #[0, 0, 0, -6, -6, 0, 4, 0, -2, -2],
  #[0, 0, 0, -6, 0, -4, -4, 0, 2, 0],
  #[0, 0, 0, -6, 0, -4, 4, 0, 2, 0],
  #[0, 0, 0, -6, 0, 0, 0, -4, -2, -4],
  #[0, 0, 0, -6, 0, 0, 0, -4, -2, 4],
  #[0, 0, 0, -6, 0, 0, 0, 4, -2, -4],
  #[0, 0, 0, -6, 0, 0, 0, 4, -2, 4],
  #[0, 0, 0, -6, 0, 4, -4, 0, 2, 0],
  #[0, 0, 0, -6, 0, 4, 4, 0, 2, 0],
  #[0, 0, 0, -6, 6, 0, -4, 0, -2, 2],
  #[0, 0, 0, -6, 6, 0, 4, 0, -2, 2],
  #[0, 0, 0, 0, -6, -4, 0, 0, -4, -2],
  #[0, 0, 0, 0, -6, -4, 0, 0, 4, -2]]
  | 12 => #[#[0, 0, 0, 0, -6, 0, -4, -4, 0, 2],
  #[0, 0, 0, 0, -6, 0, -4, 4, 0, 2],
  #[0, 0, 0, 0, -6, 0, 4, -4, 0, 2],
  #[0, 0, 0, 0, -6, 0, 4, 4, 0, 2],
  #[0, 0, 0, 0, -6, 4, 0, 0, -4, -2],
  #[0, 0, 0, 0, -6, 4, 0, 0, 4, -2],
  #[0, 0, 0, 0, 6, -4, 0, 0, -4, 2],
  #[0, 0, 0, 0, 6, -4, 0, 0, 4, 2],
  #[0, 0, 0, 0, 6, 0, -4, -4, 0, -2],
  #[0, 0, 0, 0, 6, 0, -4, 4, 0, -2],
  #[0, 0, 0, 0, 6, 0, 4, -4, 0, -2],
  #[0, 0, 0, 0, 6, 0, 4, 4, 0, -2],
  #[0, 0, 0, 0, 6, 4, 0, 0, -4, 2],
  #[0, 0, 0, 0, 6, 4, 0, 0, 4, 2],
  #[0, 0, 0, 6, -6, 0, -4, 0, 2, -2],
  #[0, 0, 0, 6, -6, 0, 4, 0, 2, -2],
  #[0, 0, 0, 6, 0, -4, -4, 0, -2, 0],
  #[0, 0, 0, 6, 0, -4, 4, 0, -2, 0],
  #[0, 0, 0, 6, 0, 0, 0, -4, 2, -4],
  #[0, 0, 0, 6, 0, 0, 0, -4, 2, 4],
  #[0, 0, 0, 6, 0, 0, 0, 4, 2, -4],
  #[0, 0, 0, 6, 0, 0, 0, 4, 2, 4],
  #[0, 0, 0, 6, 0, 4, -4, 0, -2, 0],
  #[0, 0, 0, 6, 0, 4, 4, 0, -2, 0],
  #[0, 0, 0, 6, 6, 0, -4, 0, 2, 2],
  #[0, 0, 0, 6, 6, 0, 4, 0, 2, 2],
  #[0, 0, 6, -6, -6, 0, 0, 2, 2, -2],
  #[0, 0, 6, -6, 0, -4, 0, 2, -2, 0],
  #[0, 0, 6, -6, 0, 4, 0, 2, -2, 0],
  #[0, 0, 6, -6, 6, 0, 0, 2, 2, 2],
  #[0, 0, 6, 0, -6, 0, 0, -2, -4, 2],
  #[0, 0, 6, 0, -6, 0, 0, -2, 4, 2]]
  | 13 => #[#[0, 0, 6, 0, 0, -4, 0, -2, 0, -4],
  #[0, 0, 6, 0, 0, -4, 0, -2, 0, 4],
  #[0, 0, 6, 0, 0, 0, -4, 2, -4, 0],
  #[0, 0, 6, 0, 0, 0, -4, 2, 4, 0],
  #[0, 0, 6, 0, 0, 0, 4, 2, -4, 0],
  #[0, 0, 6, 0, 0, 0, 4, 2, 4, 0],
  #[0, 0, 6, 0, 0, 4, 0, -2, 0, -4],
  #[0, 0, 6, 0, 0, 4, 0, -2, 0, 4],
  #[0, 0, 6, 0, 6, 0, 0, -2, -4, -2],
  #[0, 0, 6, 0, 6, 0, 0, -2, 4, -2],
  #[0, 0, 6, 6, -6, 0, 0, 2, -2, -2],
  #[0, 0, 6, 6, 0, -4, 0, 2, 2, 0],
  #[0, 0, 6, 6, 0, 4, 0, 2, 2, 0],
  #[0, 0, 6, 6, 6, 0, 0, 2, -2, 2],
  #[0, 6, -6, -6, 0, 0, 2, 2, -2, 0],
  #[0, 6, -6, 0, -6, 0, -2, 2, 0, -2],
  #[0, 6, -6, 0, 0, 0, 2, -2, 0, -4],
  #[0, 6, -6, 0, 0, 0, 2, -2, 0, 4],
  #[0, 6, -6, 0, 6, 0, -2, 2, 0, 2],
  #[0, 6, -6, 6, 0, 0, 2, 2, 2, 0],
  #[0, 6, 0, -6, -6, 0, 2, 0, 2, 2],
  #[0, 6, 0, -6, 0, 0, -2, -4, 2, 0],
  #[0, 6, 0, -6, 0, 0, -2, 4, 2, 0],
  #[0, 6, 0, -6, 6, 0, 2, 0, 2, -2],
  #[0, 6, 0, 0, -6, -4, -2, 0, 0, 2],
  #[0, 6, 0, 0, -6, 4, -2, 0, 0, 2],
  #[0, 6, 0, 0, 0, -4, 2, -4, 0, 0],
  #[0, 6, 0, 0, 0, -4, 2, 4, 0, 0],
  #[0, 6, 0, 0, 0, 0, -2, 0, -4, -4],
  #[0, 6, 0, 0, 0, 0, -2, 0, -4, 4],
  #[0, 6, 0, 0, 0, 0, -2, 0, 4, -4],
  #[0, 6, 0, 0, 0, 0, -2, 0, 4, 4]]
  | 14 => #[#[0, 6, 0, 0, 0, 4, 2, -4, 0, 0],
  #[0, 6, 0, 0, 0, 4, 2, 4, 0, 0],
  #[0, 6, 0, 0, 6, -4, -2, 0, 0, -2],
  #[0, 6, 0, 0, 6, 4, -2, 0, 0, -2],
  #[0, 6, 0, 6, -6, 0, 2, 0, -2, 2],
  #[0, 6, 0, 6, 0, 0, -2, -4, -2, 0],
  #[0, 6, 0, 6, 0, 0, -2, 4, -2, 0],
  #[0, 6, 0, 6, 6, 0, 2, 0, -2, -2],
  #[0, 6, 6, -6, 0, 0, 2, -2, -2, 0],
  #[0, 6, 6, 0, -6, 0, -2, -2, 0, -2],
  #[0, 6, 6, 0, 0, 0, 2, 2, 0, -4],
  #[0, 6, 6, 0, 0, 0, 2, 2, 0, 4],
  #[0, 6, 6, 0, 6, 0, -2, -2, 0, 2],
  #[0, 6, 6, 6, 0, 0, 2, -2, 2, 0],
  #[6, -6, -6, 0, 0, 2, 2, -2, 0, 0],
  #[6, -6, 0, -6, 0, -2, 2, 0, -2, 0],
  #[6, -6, 0, 0, -6, -2, -2, 0, 0, -2],
  #[6, -6, 0, 0, 0, 2, -2, 0, -4, 0],
  #[6, -6, 0, 0, 0, 2, -2, 0, 4, 0],
  #[6, -6, 0, 0, 6, -2, -2, 0, 0, 2],
  #[6, -6, 0, 6, 0, -2, 2, 0, 2, 0],
  #[6, -6, 6, 0, 0, 2, 2, 2, 0, 0],
  #[6, 0, -6, -6, 0, 2, 0, 2, 2, 0],
  #[6, 0, -6, 0, -6, -2, 0, -2, 0, 2],
  #[6, 0, -6, 0, 0, -2, -4, 2, 0, 0],
  #[6, 0, -6, 0, 0, -2, 4, 2, 0, 0],
  #[6, 0, -6, 0, 6, -2, 0, -2, 0, -2],
  #[6, 0, -6, 6, 0, 2, 0, 2, -2, 0],
  #[6, 0, 0, -6, -6, 2, 0, 0, -2, 2],
  #[6, 0, 0, -6, 0, -2, 0, 0, 2, -4],
  #[6, 0, 0, -6, 0, -2, 0, 0, 2, 4],
  #[6, 0, 0, -6, 6, 2, 0, 0, -2, -2]]
  | 15 => #[#[6, 0, 0, 0, -6, 2, 0, -4, 0, -2],
  #[6, 0, 0, 0, -6, 2, 0, 4, 0, -2],
  #[6, 0, 0, 0, 0, -2, 0, -4, -4, 0],
  #[6, 0, 0, 0, 0, -2, 0, -4, 4, 0],
  #[6, 0, 0, 0, 0, -2, 0, 4, -4, 0],
  #[6, 0, 0, 0, 0, -2, 0, 4, 4, 0],
  #[6, 0, 0, 0, 0, 2, -4, 0, 0, -4],
  #[6, 0, 0, 0, 0, 2, -4, 0, 0, 4],
  #[6, 0, 0, 0, 0, 2, 4, 0, 0, -4],
  #[6, 0, 0, 0, 0, 2, 4, 0, 0, 4],
  #[6, 0, 0, 0, 6, 2, 0, -4, 0, 2],
  #[6, 0, 0, 0, 6, 2, 0, 4, 0, 2],
  #[6, 0, 0, 6, -6, 2, 0, 0, 2, 2],
  #[6, 0, 0, 6, 0, -2, 0, 0, -2, -4],
  #[6, 0, 0, 6, 0, -2, 0, 0, -2, 4],
  #[6, 0, 0, 6, 6, 2, 0, 0, 2, -2],
  #[6, 0, 6, -6, 0, 2, 0, -2, 2, 0],
  #[6, 0, 6, 0, -6, -2, 0, 2, 0, 2],
  #[6, 0, 6, 0, 0, -2, -4, -2, 0, 0],
  #[6, 0, 6, 0, 0, -2, 4, -2, 0, 0],
  #[6, 0, 6, 0, 6, -2, 0, 2, 0, -2],
  #[6, 0, 6, 6, 0, 2, 0, -2, -2, 0],
  #[6, 6, -6, 0, 0, 2, -2, -2, 0, 0],
  #[6, 6, 0, -6, 0, -2, -2, 0, -2, 0],
  #[6, 6, 0, 0, -6, -2, 2, 0, 0, -2],
  #[6, 6, 0, 0, 0, 2, 2, 0, -4, 0],
  #[6, 6, 0, 0, 0, 2, 2, 0, 4, 0],
  #[6, 6, 0, 0, 6, -2, 2, 0, 0, 2],
  #[6, 6, 0, 6, 0, -2, -2, 0, 2, 0],
  #[6, 6, 6, 0, 0, 2, -2, 2, 0, 0]]
  | _ => #[]

private def entry (i k : ℕ) : ℤ :=
  (((rows (i / 32))[i % 32]?).getD #[])[k]?.getD 0
private def weight (k : ℕ) : ℤ := if 5 ≤ k then 3 else 1
private def dot (i j : ℕ) : ℤ :=
  weight 0 * entry i 0 * entry j 0 +
  weight 1 * entry i 1 * entry j 1 +
  weight 2 * entry i 2 * entry j 2 +
  weight 3 * entry i 3 * entry j 3 +
  weight 4 * entry i 4 * entry j 4 +
  weight 5 * entry i 5 * entry j 5 +
  weight 6 * entry i 6 * entry j 6 +
  weight 7 * entry i 7 * entry j 7 +
  weight 8 * entry i 8 * entry j 8 +
  weight 9 * entry i 9 * entry j 9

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
    (List.range 10).all (fun k => checkRow (0 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_010 :
    (List.range 10).all (fun k => checkRow (10 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_020 :
    (List.range 10).all (fun k => checkRow (20 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_030 :
    (List.range 10).all (fun k => checkRow (30 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_040 :
    (List.range 10).all (fun k => checkRow (40 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_050 :
    (List.range 10).all (fun k => checkRow (50 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_060 :
    (List.range 10).all (fun k => checkRow (60 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_070 :
    (List.range 10).all (fun k => checkRow (70 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_080 :
    (List.range 10).all (fun k => checkRow (80 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_090 :
    (List.range 10).all (fun k => checkRow (90 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_100 :
    (List.range 10).all (fun k => checkRow (100 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_110 :
    (List.range 10).all (fun k => checkRow (110 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_120 :
    (List.range 10).all (fun k => checkRow (120 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_130 :
    (List.range 10).all (fun k => checkRow (130 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_140 :
    (List.range 10).all (fun k => checkRow (140 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_150 :
    (List.range 10).all (fun k => checkRow (150 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_160 :
    (List.range 10).all (fun k => checkRow (160 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_170 :
    (List.range 10).all (fun k => checkRow (170 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_180 :
    (List.range 10).all (fun k => checkRow (180 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_190 :
    (List.range 10).all (fun k => checkRow (190 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_200 :
    (List.range 10).all (fun k => checkRow (200 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_210 :
    (List.range 10).all (fun k => checkRow (210 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_220 :
    (List.range 10).all (fun k => checkRow (220 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_230 :
    (List.range 10).all (fun k => checkRow (230 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_240 :
    (List.range 10).all (fun k => checkRow (240 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_250 :
    (List.range 10).all (fun k => checkRow (250 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_260 :
    (List.range 10).all (fun k => checkRow (260 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_270 :
    (List.range 10).all (fun k => checkRow (270 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_280 :
    (List.range 10).all (fun k => checkRow (280 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_290 :
    (List.range 10).all (fun k => checkRow (290 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_300 :
    (List.range 10).all (fun k => checkRow (300 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_310 :
    (List.range 10).all (fun k => checkRow (310 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_320 :
    (List.range 10).all (fun k => checkRow (320 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_330 :
    (List.range 10).all (fun k => checkRow (330 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_340 :
    (List.range 10).all (fun k => checkRow (340 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_350 :
    (List.range 10).all (fun k => checkRow (350 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_360 :
    (List.range 10).all (fun k => checkRow (360 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_370 :
    (List.range 10).all (fun k => checkRow (370 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_380 :
    (List.range 10).all (fun k => checkRow (380 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_390 :
    (List.range 10).all (fun k => checkRow (390 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_400 :
    (List.range 10).all (fun k => checkRow (400 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_410 :
    (List.range 10).all (fun k => checkRow (410 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_420 :
    (List.range 10).all (fun k => checkRow (420 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_430 :
    (List.range 10).all (fun k => checkRow (430 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_440 :
    (List.range 10).all (fun k => checkRow (440 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_450 :
    (List.range 10).all (fun k => checkRow (450 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_460 :
    (List.range 10).all (fun k => checkRow (460 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_470 :
    (List.range 10).all (fun k => checkRow (470 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_480 :
    (List.range 10).all (fun k => checkRow (480 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_490 :
    (List.range 10).all (fun k => checkRow (490 + k)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem checked_500 :
    (List.range 10).all (fun k => checkRow (500 + k)) = true := by decide +kernel

private theorem checked (i : ℕ) (hi : i < 510) : checkRow i = true := by
  by_cases h10 : i < 10
  · exact row_of_block 0 10 i checked_000 (by omega) (by omega)
  by_cases h20 : i < 20
  · exact row_of_block 10 10 i checked_010 (by omega) (by omega)
  by_cases h30 : i < 30
  · exact row_of_block 20 10 i checked_020 (by omega) (by omega)
  by_cases h40 : i < 40
  · exact row_of_block 30 10 i checked_030 (by omega) (by omega)
  by_cases h50 : i < 50
  · exact row_of_block 40 10 i checked_040 (by omega) (by omega)
  by_cases h60 : i < 60
  · exact row_of_block 50 10 i checked_050 (by omega) (by omega)
  by_cases h70 : i < 70
  · exact row_of_block 60 10 i checked_060 (by omega) (by omega)
  by_cases h80 : i < 80
  · exact row_of_block 70 10 i checked_070 (by omega) (by omega)
  by_cases h90 : i < 90
  · exact row_of_block 80 10 i checked_080 (by omega) (by omega)
  by_cases h100 : i < 100
  · exact row_of_block 90 10 i checked_090 (by omega) (by omega)
  by_cases h110 : i < 110
  · exact row_of_block 100 10 i checked_100 (by omega) (by omega)
  by_cases h120 : i < 120
  · exact row_of_block 110 10 i checked_110 (by omega) (by omega)
  by_cases h130 : i < 130
  · exact row_of_block 120 10 i checked_120 (by omega) (by omega)
  by_cases h140 : i < 140
  · exact row_of_block 130 10 i checked_130 (by omega) (by omega)
  by_cases h150 : i < 150
  · exact row_of_block 140 10 i checked_140 (by omega) (by omega)
  by_cases h160 : i < 160
  · exact row_of_block 150 10 i checked_150 (by omega) (by omega)
  by_cases h170 : i < 170
  · exact row_of_block 160 10 i checked_160 (by omega) (by omega)
  by_cases h180 : i < 180
  · exact row_of_block 170 10 i checked_170 (by omega) (by omega)
  by_cases h190 : i < 190
  · exact row_of_block 180 10 i checked_180 (by omega) (by omega)
  by_cases h200 : i < 200
  · exact row_of_block 190 10 i checked_190 (by omega) (by omega)
  by_cases h210 : i < 210
  · exact row_of_block 200 10 i checked_200 (by omega) (by omega)
  by_cases h220 : i < 220
  · exact row_of_block 210 10 i checked_210 (by omega) (by omega)
  by_cases h230 : i < 230
  · exact row_of_block 220 10 i checked_220 (by omega) (by omega)
  by_cases h240 : i < 240
  · exact row_of_block 230 10 i checked_230 (by omega) (by omega)
  by_cases h250 : i < 250
  · exact row_of_block 240 10 i checked_240 (by omega) (by omega)
  by_cases h260 : i < 260
  · exact row_of_block 250 10 i checked_250 (by omega) (by omega)
  by_cases h270 : i < 270
  · exact row_of_block 260 10 i checked_260 (by omega) (by omega)
  by_cases h280 : i < 280
  · exact row_of_block 270 10 i checked_270 (by omega) (by omega)
  by_cases h290 : i < 290
  · exact row_of_block 280 10 i checked_280 (by omega) (by omega)
  by_cases h300 : i < 300
  · exact row_of_block 290 10 i checked_290 (by omega) (by omega)
  by_cases h310 : i < 310
  · exact row_of_block 300 10 i checked_300 (by omega) (by omega)
  by_cases h320 : i < 320
  · exact row_of_block 310 10 i checked_310 (by omega) (by omega)
  by_cases h330 : i < 330
  · exact row_of_block 320 10 i checked_320 (by omega) (by omega)
  by_cases h340 : i < 340
  · exact row_of_block 330 10 i checked_330 (by omega) (by omega)
  by_cases h350 : i < 350
  · exact row_of_block 340 10 i checked_340 (by omega) (by omega)
  by_cases h360 : i < 360
  · exact row_of_block 350 10 i checked_350 (by omega) (by omega)
  by_cases h370 : i < 370
  · exact row_of_block 360 10 i checked_360 (by omega) (by omega)
  by_cases h380 : i < 380
  · exact row_of_block 370 10 i checked_370 (by omega) (by omega)
  by_cases h390 : i < 390
  · exact row_of_block 380 10 i checked_380 (by omega) (by omega)
  by_cases h400 : i < 400
  · exact row_of_block 390 10 i checked_390 (by omega) (by omega)
  by_cases h410 : i < 410
  · exact row_of_block 400 10 i checked_400 (by omega) (by omega)
  by_cases h420 : i < 420
  · exact row_of_block 410 10 i checked_410 (by omega) (by omega)
  by_cases h430 : i < 430
  · exact row_of_block 420 10 i checked_420 (by omega) (by omega)
  by_cases h440 : i < 440
  · exact row_of_block 430 10 i checked_430 (by omega) (by omega)
  by_cases h450 : i < 450
  · exact row_of_block 440 10 i checked_440 (by omega) (by omega)
  by_cases h460 : i < 460
  · exact row_of_block 450 10 i checked_450 (by omega) (by omega)
  by_cases h470 : i < 470
  · exact row_of_block 460 10 i checked_460 (by omega) (by omega)
  by_cases h480 : i < 480
  · exact row_of_block 470 10 i checked_470 (by omega) (by omega)
  by_cases h490 : i < 490
  · exact row_of_block 480 10 i checked_480 (by omega) (by omega)
  by_cases h500 : i < 500
  · exact row_of_block 490 10 i checked_490 (by omega) (by omega)
  exact row_of_block 500 10 i checked_500 (by omega) (by omega)

private theorem dot_positive (i : Fin 510) : 0 < dot i i :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checked i i.isLt)).1

private theorem acceptable_of_lt {i j : Fin 510} (h : j.val < i.val) :
    acceptable i j := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked i i.isLt)).2
    j.val (List.mem_range.mpr h)
  rcases Bool.or_eq_true_iff.mp check with h₁ | h₂
  · exact Or.inl (of_decide_eq_true h₁)
  · exact Or.inr (of_decide_eq_true h₂)

private noncomputable def raw (i : Fin 510) (k : Fin 10) : ℝ :=
  (entry i k : ℝ) * Real.sqrt (weight k)

private theorem raw_inner (i j : Fin 510) :
    (∑ k : Fin 10, raw i k * raw j k) = (dot i j : ℝ) := by
  have hterm (k : Fin 10) : raw i k * raw j k =
      ((weight k * entry i k * entry j k : ℤ) : ℝ) := by
    have hw : 0 ≤ (weight k : ℝ) := by unfold weight; split <;> norm_num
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

private noncomputable def point (i : Fin 510) (k : Fin 10) : ℝ :=
  raw i k / Real.sqrt (dot i i)

private theorem point_inner (i j : Fin 510) :
    (∑ k : Fin 10, point i k * point j k) =
      (dot i j : ℝ) / (Real.sqrt (dot i i) * Real.sqrt (dot j j)) := by
  simp_rw [point, div_mul_div_comm, div_eq_mul_inv]
  rw [← Finset.sum_mul, raw_inner]

theorem target_bound : target_pred (510) := by
  refine ⟨510, point, le_rfl, ?_, ?_⟩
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
