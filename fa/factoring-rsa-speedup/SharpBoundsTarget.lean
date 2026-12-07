import Mathlib

namespace SharpBounds

/-- Equal-bit RSA 3D Minkowski BSGS speedup factor S ≥ 1 over unwheeled baby-step giant-step. -/
def MinkowskiRSASpeedup (S : ℝ) : Prop :=
  1 ≤ S ∧ ∃ (W : ℕ), 1 ≤ W ∧ W ≤ 30030 ∧
    S ≤ ((W : ℝ) / (Nat.totient W : ℝ)) * (4 : ℝ)

end SharpBounds
namespace SharpBounds
private theorem phi_wheel : Nat.totient 30030 = 5760 := by
  change Nat.totient (13 * (11 * (7 * (5 * (3 * 2))))) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 2310)]
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 210)]
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 30)]
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 6)]
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 2)]
  norm_num [Nat.totient_prime (by decide : Nat.Prime 13), Nat.totient_prime (by decide : Nat.Prime 11), Nat.totient_prime (by decide : Nat.Prime 7), Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime (by decide : Nat.Prime 2)]
theorem target_bound : MinkowskiRSASpeedup (1001 / 48) := by
  refine ⟨by norm_num, 30030, by decide, le_rfl, ?_⟩
  rw [phi_wheel]
  norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
