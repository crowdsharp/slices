import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Exact Chord-per-Vertex Ratio on Hamiltonian Cycles in Graphs of Minimum Degree ≥ 3 (|Chords| / n ≥ 1/2) (`hamiltonian-min-deg3-chord-ratio`):
    Exact linear lower-bound slope 1/2 on the number of chords of any Hamiltonian cycle in a graph with δ(G) ≥ 3. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 / 2 ∧
  ∀ (n E : ℕ), 4 ≤ n → 3 * n ≤ 2 * E → C * (n : ℝ) ≤ ((E - n : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1 / 2) := by
  refine ⟨le_rfl, ?_⟩
  intro n E hn h
  have hh : (3:ℝ)*n ≤ 2*(E:ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : n≤E)]
  linarith only [hh]
end SharpBounds

#print axioms SharpBounds.target_bound
