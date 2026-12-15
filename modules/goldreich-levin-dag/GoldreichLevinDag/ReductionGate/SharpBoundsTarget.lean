import GoldreichLevinDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
namespace GoldreichLevinDag.ReductionGate
open GoldreichLevinDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro _ parseval markov n g ε hε hg
  have hsum : (∑ r : Fin n → Bool, (g r) ^ 2) ≤ (2 ^ n : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin n → Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        simpa only [sq_abs, one_pow] using
          (sq_le_sq₀ (abs_nonneg (g r)) zero_le_one).2 (hg r)
      _ = _ := by simp [Fintype.card_pi_const]
  have hn : 0 < (2 ^ n : ℝ) := pow_pos zero_lt_two n
  have henergy : (∑ x : Fin n → Bool, (walshCoeff g x) ^ 2) ≤ 1 := by
    rw [parseval, one_div_mul_eq_div]
    exact (div_le_one hn).2 hsum
  have h := markov n (walshCoeff g) (2 * ε) (mul_pos zero_lt_two hε) henergy
  convert h using 1 <;> ring
#print axioms reduction_gate_ok
end GoldreichLevinDag.ReductionGate
