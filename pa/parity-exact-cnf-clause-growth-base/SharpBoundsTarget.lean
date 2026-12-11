import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Depth-2 CNF/DNF Clause Growth Base for n-Bit Parity (2^{n−1}, Base C = 2) (`parity-exact-cnf-clause-growth-base`):
    Exact exponential base 2 in the 2^{n−1} clause count required by any CNF or DNF computing n-bit Parity. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * (C ^ n) ≤ ((2 ^ (n - 1) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (2) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ,n=m+1 := ⟨n-1,by omega⟩
  apply le_of_eq
  simp only [Nat.add_sub_cancel, Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring
end SharpBounds

#print axioms SharpBounds.target_bound
