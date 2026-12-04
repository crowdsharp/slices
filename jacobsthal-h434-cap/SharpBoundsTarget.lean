import H434.Sieve27
import Mathlib

namespace SharpBounds

def JacobsthalH434Cap (U : ℕ) (h : ℕ → ℕ) : Prop :=
  h 434 ≤ U

end SharpBounds

namespace SharpBounds

open JacobsthalFormal

/-- Jacobsthal's function on the product of the first `k` primes. -/
noncomputable def h (k : ℕ) : ℕ := jacobsthal (JacobsthalFormal.primorial k)

theorem target_bound : JacobsthalH434Cap 173106 h := by
  change jacobsthal (JacobsthalFormal.primorial 434) ≤ 2 * 86553
  rw [primorial_parity (by decide : 0 < (434 : ℕ))]
  apply (jacobsthal_le_iff (mul_pos (by decide : 0 < (2 : ℕ)) (oddPrimorial_pos 434))).mpr
  exact jacobsthal_of_odd_lower (oddPrimorial_odd 434)
    (lower_weaken (by decide : 1 ≤ (2 : ℕ)) JacobsthalH434.lower_434_86553)

end SharpBounds

#print axioms SharpBounds.target_bound

