import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b33-faulhaber-power-sum-upper-c/ (exclude .lake/) -/


namespace SharpBounds

/-- Faulhaber Power-Sum Integral Comparison ∑_{j<m} j^k ≤ C · m^{k+1}/(k+1) (`sum_{j=1}^{m-1} j^k <= C * m^(k+1) / (k + 1)  (all m, k >= 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (m k : ℕ), 1 ≤ m → 1 ≤ k → ((Finset.range m).sum (fun j => (j : ℝ) ^ k)) ≤ C * ((m : ℝ) ^ (k + 1) / ((k : ℝ) + 1))

private theorem pow_tangent_one (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x^(k+1) + x^k*((k : ℝ)+1) ≤ (x+1)^(k+1) := by
  induction k with
  | zero => simp only [pow_one, pow_zero, Nat.cast_zero, zero_add, one_mul, le_refl]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ x+1 by positivity)
    have hp : 0 ≤ x^k*((k : ℝ)+1) := by positivity
    simp only [Nat.cast_succ, pow_succ] at h ⊢
    nlinarith only [h, hp]

theorem target_bound : target_pred (1) := by
  intro m k hm hk
  clear hm hk
  rw [one_mul]
  have hcoef : 0 < (k : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hcoef).2
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, Nat.cast_zero, pow_succ, mul_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, Nat.cast_succ]
    exact (add_le_add ih (le_refl ((m : ℝ)^k * ((k : ℝ)+1)))).trans
      (pow_tangent_one _ _ (Nat.cast_nonneg m))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
