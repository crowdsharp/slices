/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-erdos-straus-prime-reduction/ (or sharded slices/er/b23-erdos-straus-prime-reduction/; exclude .lake/) -/

module

public import Mathlib

@[expose] public section

namespace SharpBounds

/-- Airtight Mathlib-bound spec: if `4/p = 1/x + 1/y + 1/z` holds for every prime `p`,
    then it holds for every integer `n ≥ N₀` (sharp optimal `N₀ = 2`). -/
def B23ErdosStrausPrimeReductionBound (N₀ : ℝ) : Prop :=
  2 ≤ N₀ ∧
  ((∀ p : ℕ, p.Prime → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) →
   ∀ n : ℕ, N₀ ≤ (n : ℝ) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z)

/-- Scale the three denominators of a prime divisor by its cofactor. -/
theorem target_bound : B23ErdosStrausPrimeReductionBound 2 := by
  refine ⟨le_rfl, ?_⟩
  intro hprime n hn
  have hn₂ : 2 ≤ n := by exact_mod_cast hn
  obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p * k)
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := hprime p hp
  refine ⟨x * k, y * k, z * k, Nat.mul_pos hx hk, Nat.mul_pos hy hk, Nat.mul_pos hz hk, ?_⟩
  simpa only [Nat.cast_mul, add_div, div_div] using congrArg (fun q : ℚ => q / k) h

end SharpBounds

#print axioms SharpBounds.target_bound
