import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Divisor Summatory D(200) = ∑_{k≤200} ⌊200/k⌋ ≥ C (Exact 1098) (Exact lattice points under hyperbola xy ≤ 200). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 200, 200 / k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def divisorSum (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorSum N k + N / (k + 1)

private theorem divisorSum_eq_sum (N k : ℕ) :
    divisorSum N k = ∑ j ∈ Finset.Icc 1 k, N / j := by
  induction k with
  | zero => simp [divisorSum]
  | succ k ih =>
    rw [divisorSum, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

set_option maxRecDepth 2048 in
private theorem exact_divisor_sum : (∑ j ∈ Finset.Icc 1 200, 200 / j : ℕ) = 1098 :=
  (divisorSum_eq_sum 200 200).symm.trans (show divisorSum 200 200 = 1098 from rfl)

theorem target_bound : target_pred (1098 : ℝ) := by
  unfold target_pred
  rw [exact_divisor_sum]
  norm_num

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : C ≤ (1098 : ℝ) := by
  unfold target_pred at hc
  rw [exact_divisor_sum] at hc
  norm_num at hc
  exact hc

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
