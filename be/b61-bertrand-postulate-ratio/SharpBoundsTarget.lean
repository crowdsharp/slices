import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Bertrand's postulate consecutive-prime ratio: `Nat.nth Nat.Prime (n + 1) ≤ C * Nat.nth Nat.Prime n` (`C = 2`, sharp `5/3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ,
    (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ C * (Nat.nth Nat.Prime n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num,?_⟩
  intro n
  have hnp := (Nat.prime_nth_prime n).ne_zero
  obtain ⟨q,hq,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) hnp
  have hnext : Nat.nth Nat.Prime (n+1) ≤ q := by
    by_contra! h
    exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hq)
  exact_mod_cast (hnext.trans hle)

end SharpBounds

#print axioms SharpBounds.target_bound
