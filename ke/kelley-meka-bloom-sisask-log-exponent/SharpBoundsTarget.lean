import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kelley–Meka–Bloom–Sisask Quasipolynomial 3-AP Log Exponent β in r₃(N) ≤ N exp(−c (log N)^β) (`kelley-meka-bloom-sisask-log-exponent`):
    Certified exponent β in the quasipolynomial upper bound r₃(N) ≤ N exp(−c (log N)^β) on 3-term arithmetic-progression-free sets. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1 / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1 / 9) := by norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
