import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Lucas Divisor Multiplier Floor k = (p − 1) / 2⁷ ≥ C Across Prime Divisors p ∣ F₅ = 2³² + 1 (`forall p prime, p | (2^32 + 1) -> (p - 1) / 128 >= C  (sharp minimum k = 5 at p = 641 = 5*128 + 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ 32 + 1) → C * 128 ≤ ((p : ℝ) - 1)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (5) := by
  intro p hp
  have hmin : 641 ≤ p := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt 5 p (by decide) hp.1 hp.2
    norm_num at hk
    have hk' : k < 5 := by omega
    interval_cases k <;> norm_num [hk] at hp
  have hcast : (641:ℝ) ≤ (p:ℝ) := by exact_mod_cast hmin
  linarith only [hcast]

end SharpBounds

#print axioms SharpBounds.target_bound
