import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — 2-Selmer Implied Average Elliptic-Curve Rank Upper Bound (Avg(rank) ≤ C = 3/2) (`bhargava-shankar-2selmer-rank-cap`):
    Immediate average-rank upper bound 3/2 from Avg(#Sel₂) = 3 and r ≤ 2^r / 2 (later improved to 0.885 via 5-Selmer). -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) / 2 ≤ C ∧ ∀ r : ℕ, ((r : ℝ)) ≤ (C / 3) * ((2 ^ r : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3 / 2) := by
  have bound (r : ℕ) : 2*r ≤ 2^r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      cases n with
      | zero => norm_num
      | succ n =>
        rw [pow_succ]
        omega
  refine ⟨by norm_num, ?_⟩
  intro r
  have h : 2*(r:ℝ) ≤ ((2^r:ℕ):ℝ) := by exact_mod_cast bound r
  linarith only [h]
end SharpBounds

#print axioms SharpBounds.target_bound
