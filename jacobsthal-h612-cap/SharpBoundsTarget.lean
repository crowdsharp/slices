import H612.Sieve5_0
import Mathlib

namespace SharpBounds

def JacobsthalCapAt (k U : ℕ) (h : ℕ → ℕ) : Prop :=
  h k ≤ U

end SharpBounds

namespace SharpBounds

open JacobsthalFormal

/-- Jacobsthal's function on the product of the first `k` primes. -/
noncomputable def h (k : ℕ) : ℕ := jacobsthal (JacobsthalFormal.primorial k)

theorem target_bound : JacobsthalCapAt 612 447164 h := by
  change jacobsthal (JacobsthalFormal.primorial 612) ≤ 2 * 223582
  rw [primorial_parity (by decide : 0 < (612 : ℕ))]
  apply (jacobsthal_le_iff (mul_pos (by decide : 0 < (2 : ℕ)) (oddPrimorial_pos 612))).mpr
  exact jacobsthal_of_odd_lower (oddPrimorial_odd 612)
    (lower_weaken (by decide : 1 ≤ (389 : ℕ)) JacobsthalH612.lower_612_223582)

end SharpBounds

#print axioms SharpBounds.target_bound


