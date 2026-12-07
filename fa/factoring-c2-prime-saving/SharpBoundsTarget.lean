import Mathlib

namespace SharpBounds

/-- Second-order sub-logarithmic saving constant c₂' > 0 in stride-traded 30,030-wheel block ratios. -/
def FactoringC2PrimeSaving (S : ℝ) : Prop :=
  0 < S ∧ ∀ k : ℕ, 10 ≤ k →
    S ≤ (1 - ((Nat.totient 30030 : ℝ) / 30030) ^ ((3 : ℝ) / 4)) / 10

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
theorem target_bound : FactoringC2PrimeSaving (71016531071 / 1000000000000) := by
  refine ⟨by norm_num, fun _ _ => ?_⟩
  rw [phi_wheel]
  let q : ℝ := (5760 : ℝ) / 30030
  have hq : 0 ≤ q := by norm_num [q]
  have he : (q ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = q ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hq]
    norm_num
  have hu : q ^ ((3 : ℝ)/4) ≤ 28983468929/100000000000 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num) (by decide : (4 : ℕ) ≠ 0)
    rw [he] at hh
    norm_num [q] at hh
  change _ ≤ (1 - q ^ ((3 : ℝ)/4)) / 10
  linarith only [hu]
end SharpBounds
#print axioms SharpBounds.target_bound
