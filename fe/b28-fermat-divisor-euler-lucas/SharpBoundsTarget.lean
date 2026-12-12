import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Real.Basic

namespace SharpBounds

/-- Locked Mathlib-bound specification for b28-fermat-divisor-euler-lucas. -/
def target_pred (C : ℝ) : Prop :=
  C = 1 ∧ ∀ (n q : ℕ), 2 ≤ n → Nat.Prime q → q ∣ (2 ^ (2 ^ n) + 1) → q % (2 ^ (n + 2)) = 1

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  refine ⟨rfl,?_⟩
  intro n q hn hq hd
  obtain ⟨k,rfl⟩ := Nat.fermat_primeFactors_one_lt n q hn hq hd
  have hm : 1 < (2:ℕ)^(n+2) := one_lt_pow₀ (by decide) (by omega)
  rw [Nat.add_mod]
  simp [Nat.mul_mod, Nat.mod_eq_of_lt hm]

end SharpBounds

#print axioms SharpBounds.target_bound
