import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace SharpBounds

/-- Legendre's formula upper bound on `padicValNat p (n!)`: `v_p(n!) ≤ C * n / (p - 1)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
    (padicValNat p (Nat.factorial n) : ℝ) ≤ C * (n : ℝ) / ((p : ℝ) - 1)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro p n hp hn
  letI : Fact p.Prime := ⟨hp⟩
  have hn' : n ≠ 0 := by omega
  have hNatCast : (((p-1 : ℕ):ℝ))*(multiplicity p (Nat.factorial n):ℝ) < n := by
    exact_mod_cast (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn')
  have hcast : ((p:ℝ)-1)*(padicValNat p (Nat.factorial n):ℝ) < n := by
    simpa only [Nat.cast_sub hp.one_lt.le,Nat.cast_one,Nat.padicValNat_def] using hNatCast
  have hpos : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  simpa only [one_mul] using (le_div_iff₀ hpos).mpr (by
    rw [mul_comm]
    exact hcast.le)

end SharpBounds

#print axioms SharpBounds.target_bound
