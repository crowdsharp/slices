import Mathlib.NumberTheory.Bertrand
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `n ≥ 1`, there exists a prime `p` with
    `n < p ≤ (1 + ε) * n` (Bertrand's postulate: `ε = 1`). -/
def B20ErdosBertrand1932Bound (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (1 + ε) * (n : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : B20ErdosBertrand1932Bound (1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  obtain ⟨p,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p,hp,ha,by norm_num; exact_mod_cast hb⟩
end SharpBounds

#print axioms SharpBounds.target_bound
