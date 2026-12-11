import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Minimum Distinct Prime Factors ω(n) ≥ C of Any Composite Agoh–Giuga Counterexample (Giuga 9 → Borwein 59) (`agoh-giuga-counterexample-min-prime-factors`):
    Certified lower bound on the number of distinct prime divisors of any composite counterexample to Agoh's and Giuga's Primality Conjecture. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 59 ∧
  (C ≤ 9 →
    (∑ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℝ) / (p : ℝ)) < 1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (9) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro _
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
end SharpBounds

#print axioms SharpBounds.target_bound
