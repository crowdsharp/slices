import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Basic

namespace SharpBounds

/-- Fermat 3-Mod-4 Quadratic Obstruction: Smallest Prime p ≡ 3 (mod 4) Blocking Sums of Two Coprime Squares (`min {p prime : forall a b, p | (a^2 + b^2) -> p | a and p | b} = C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ p : ℕ, p.Prime → (p : ℝ) < C → ∃ a b : ℕ, ¬ (p ∣ a) ∧ p ∣ (a ^ 2 + b ^ 2)) ∧ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C ∧ ∀ a b : ℕ, p ∣ (a ^ 2 + b ^ 2) → p ∣ a ∧ p ∣ b

end SharpBounds

namespace SharpBounds

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (3 : ℝ) := by
  unfold target_pred
  constructor
  · intro p hp h
    have hlt : p < 3 := by exact_mod_cast h
    have hp' : p = 2 := by have := hp.two_le; omega
    subst p
    exact ⟨1,1,by norm_num,by norm_num⟩
  · refine ⟨3, by norm_num, le_rfl, ?_⟩
    intro a b h
    have hz := Nat.dvd_iff_mod_eq_zero.mp h
    rw [Nat.add_mod, Nat.pow_mod a 2 3, Nat.pow_mod b 2 3] at hz
    have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
    have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    interval_cases (a % 3) <;> interval_cases (b % 3) <;> norm_num at *
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
