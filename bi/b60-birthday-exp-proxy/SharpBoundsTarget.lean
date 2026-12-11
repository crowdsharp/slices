import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Birthday no-collision exponential bound: `∏_{j<k} (1 - j/N) ≤ exp(-C * k*(k-1)/N)` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N k : ℕ, 1 ≤ k → k ≤ N →
    ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ)) ≤
      Real.exp (-C * ((k : ℝ) * ((k : ℝ) - 1)) / (N : ℝ))

end SharpBounds

namespace SharpBounds

private theorem sum_indices (k : ℕ) : (∑ i ∈ Finset.range k, (i : ℝ)) = k * ((k:ℝ)-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem target_bound : target_pred (1/2 : ℝ) := by
  intro N k hk hN
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ ∏ j ∈ Finset.range k, Real.exp (-(j:ℝ)/(N:ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro j hj
        have h : (j:ℝ) ≤ N := by exact_mod_cast ((Nat.le_of_lt (Finset.mem_range.mp hj)).trans hN)
        linarith [(div_le_one hpos).2 h]
      · intro j _
        simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(j:ℝ)/(N:ℝ))
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_indices]
      ring

end SharpBounds

#print axioms SharpBounds.target_bound
