import H188.Sieve05
import Mathlib

namespace SharpBounds

def JacobsthalH188Cap (U : ℕ) (h : ℕ → ℕ) : Prop :=
  h 188 ≤ U

end SharpBounds

namespace SharpBounds

open JacobsthalFormal

/-- Jacobsthal's function on the product of the first `k` primes. -/
noncomputable def h (k : ℕ) : ℕ := jacobsthal (JacobsthalFormal.primorial k)

theorem target_bound : JacobsthalH188Cap 24984 h := by
  change jacobsthal (JacobsthalFormal.primorial 188) ≤ 2 * 12492
  rw [primorial_parity (by decide : 0 < (188 : ℕ))]
  apply (jacobsthal_le_iff (mul_pos (by decide : 0 < (2 : ℕ)) (oddPrimorial_pos 188))).mpr
  exact jacobsthal_of_odd_lower (oddPrimorial_odd 188)
    (lower_weaken (by decide : 1 ≤ (5 : ℕ)) JacobsthalH188.lower_188_12492)

end SharpBounds

#print axioms SharpBounds.target_bound

