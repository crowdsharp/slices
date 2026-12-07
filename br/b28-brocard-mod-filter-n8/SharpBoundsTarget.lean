import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Elementary modular exclusion for Brocard's problem `n! + 1 = m²` (`n ≥ 5`): upper bound `C ≥ 0` on
    the count of solutions `(n, m)` with `n ≥ 5` violating `m ≡ ±1 (mod 10)` (`C = 0` exact). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ S : Finset (ℕ × ℕ),
    (∀ u ∈ S, 5 ≤ u.1 ∧ Nat.factorial u.1 + 1 = u.2 ^ 2 ∧ u.2 % 10 ≠ 1 ∧ u.2 % 10 ≠ 9) →
    (S.card : ℝ) ≤ C

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 0 := by
  refine ⟨le_rfl,?_⟩
  intro S h
  have empty : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hn,he,h1,h9⟩ := h u hu
    have d : 10 ∣ u.1.factorial := dvd_trans (by decide : 10 ∣ (5:ℕ).factorial) (Nat.factorial_dvd_factorial hn)
    have z : u.2^2%10=1 := by rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd d]
    have tab : ∀ i ∈ Finset.range 10, i^2%10=1 → i=1 ∨ i=9 := by decide
    exact (tab (u.2%10) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) (by rwa [← Nat.pow_mod])).elim h1 h9
  simp [empty]
end SharpBounds
#print axioms SharpBounds.target_bound
