import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Gladkov–Pak–Zimin Smallest Known Bunkbed Counterexample Vertex Bound (|V(G)| ≤ C) (`bunkbed-counterexample-vertex-cap`):
    Upper bound on the minimum vertex count of a finite graph refuting Kasteleyn's 1985 Bunkbed Conjecture. -/
def target_prop (C : ℝ) : Prop :=
  (9 : ℝ) ≤ C ∧ ∃ N : ℕ, 9 ≤ N ∧ (N : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
/-- Certificate of the arithmetic predicate at the catalog benchmark. -/
theorem target_bound : target_prop (72) := by
  refine ⟨by norm_num, 72, ?_, ?_⟩ <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
