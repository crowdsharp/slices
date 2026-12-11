import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Peak Initial Ramanujan-to-Index Ratio max_{1≤n≤5} R_n / p_{2n} ≤ C (Attained at R₂ / p₄ = 11/7) (`max_{(R_n, p_{2n}) in {(2,3),(11,7),(17,13),(29,19),(41,29)}} R_n / p_{2n} <= C  (2 -> sharp 11/7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ rp ∈ ({(2, 3), (11, 7), (17, 13), (29, 19), (41, 29)} : Finset (ℕ × ℕ)), (rp.1 : ℝ) / (rp.2 : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (11/7) := by
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
