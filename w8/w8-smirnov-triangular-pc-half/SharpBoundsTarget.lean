import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Critical Site Percolation Probability on the Triangular Lattice (p_c = C, Exact C = 1/2) (`w8-smirnov-triangular-pc-half`):
    By self-matching of the triangular lattice (Kesten 1982), p_c = 1/2 exactly. -/
def target_pred (C : ℝ) : Prop := (1 / 2 : ℝ) ≤ C ∧ C ≤ 1 / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 2) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
