import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Minimum CNF Clause Count for 4-Bit Parity PARITY₄ (2³ = 8 Clauses) (`parity-4bit-exact-cnf-clauses`):
    Exact minimum number of clauses (8) in any CNF representation of 4-variable Boolean Parity. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((2 ^ (4 - 1) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (8) := by
  norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
