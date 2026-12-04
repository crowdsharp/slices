import H335.Sieve15
import Mathlib

namespace SharpBounds

def JacobsthalH335Cap (U : ℕ) (h : ℕ → ℕ) : Prop :=
  h 335 ≤ U

end SharpBounds

namespace SharpBounds

open JacobsthalFormal

/-- Jacobsthal's function on the product of the first `k` primes. -/
noncomputable def h (k : ℕ) : ℕ := jacobsthal (JacobsthalFormal.primorial k)

theorem target_bound : JacobsthalH335Cap 91662 h := by
  change jacobsthal (JacobsthalFormal.primorial 335) ≤ 2 * 45831
  rw [primorial_parity (by decide : 0 < (335 : ℕ))]
  apply (jacobsthal_le_iff (mul_pos (by decide : 0 < (2 : ℕ)) (oddPrimorial_pos 335))).mpr
  exact jacobsthal_of_odd_lower (oddPrimorial_odd 335)
    (lower_weaken (by decide : 1 ≤ (47 : ℕ)) JacobsthalH335.lower_335_45831)

end SharpBounds

#print axioms SharpBounds.target_bound
