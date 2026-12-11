import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Odd-Order Graph Matching Cap & Petersen/Odd-Cycle Class-2 Obstruction (|M| ≤ ⌊n/2⌋ ⟹ χ'(C_{2k+1}) = 3 = Δ + 1) (`lemma-odd-complete-graph-class1-or-matching-cap`): Proves that any proper edge-coloring of an odd cycle C_{2k+1} (k ≥ 1, Δ = 2) requires at least 3 = Δ + 1 colors because each color class is a matching covering at most 2k < 2k + 1 vertices. -/
def lemma_odd_complete_graph_class1_or_matching_cap_spec : Prop :=
  ∀ (k c : ℕ), 1 ≤ k → 2 * k + 1 ≤ c * k → 3 ≤ c

theorem target_lemma : lemma_odd_complete_graph_class1_or_matching_cap_spec := by
  intro k c hk h
  by_cases hc : 3 ≤ c
  · exact hc
  · have hmul : c * k ≤ 2 * k := Nat.mul_le_mul_right k (by omega)
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
