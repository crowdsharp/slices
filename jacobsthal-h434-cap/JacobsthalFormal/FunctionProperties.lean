import JacobsthalFormal.TotientPeriod
import JacobsthalFormal.TailDeletion

namespace JacobsthalFormal
open JacobsthalLean

theorem jacobsthal_pos {m : ℕ} (hm : 0 < m) : 0 < jacobsthal m :=
  (jacobsthal_spec hm).1

theorem jacobsthal_le_modulus {m : ℕ} (hm : 0 < m) : jacobsthal m ≤ m := by
  apply (jacobsthal_le_iff hm).mpr
  refine ⟨hm, fun a => ?_⟩
  rw [coprimeCount_period_totient]
  exact Nat.totient_pos.mpr hm

theorem jacobsthal_dvd_mono {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) : jacobsthal m ≤ jacobsthal M :=
  (jacobsthal_le_iff hm).mpr ((jacobsthal_spec hM).of_dvd hd)

theorem jacobsthal_prime_cover_mono {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ M) : jacobsthal m ≤ jacobsthal M :=
  (jacobsthal_le_iff hm).mpr (jacobsthal_of_prime_cover hcover (jacobsthal_spec hM))

/-- The least-value function depends only on the set of prime divisors. -/
theorem jacobsthal_eq_of_prime_divisors {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hsame : ∀ p, Nat.Prime p → (p ∣ m ↔ p ∣ M)) : jacobsthal m = jacobsthal M := by
  apply Nat.le_antisymm
  · exact jacobsthal_prime_cover_mono hm hM (fun p hp => (hsame p hp).mp)
  · exact jacobsthal_prime_cover_mono hM hm (fun p hp => (hsame p hp).mpr)

/-- Replacing a positive modulus by any positive power leaves its Jacobsthal value unchanged. -/
theorem jacobsthal_pow {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    jacobsthal (m ^ k) = jacobsthal m := by
  apply jacobsthal_eq_of_prime_divisors (pow_pos hm k) hm
  intro p hp
  exact ⟨hp.dvd_of_dvd_pow, fun hd => dvd_trans hd (dvd_pow_self m (Nat.ne_of_gt hk))⟩

end JacobsthalFormal
