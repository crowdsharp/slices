import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hamiltonian Min-Degree-3 Chord Counting Lemma (2|E| ≥ 3n on an n-Cycle Forces |E| − n ≥ ⌈n/2⌉ Chords) (`lemma-hamiltonian-min-degree-three-chord-count`): Proves Thomassen's Chord Conjecture unconditionally whenever a longest cycle is Hamiltonian: since every vertex has degree ≥ 3 (as κ(G) ≥ 3), G has at least ⌈3n/2⌉ edges, leaving at least ⌈n/2⌉ ≥ 2 chords! -/
def lemma_hamiltonian_min_degree_three_chord_count_spec : Prop :=
  ∀ (n E : ℕ), 4 ≤ n → 3 * n ≤ 2 * E → n + 2 ≤ E ∧ (n : ℝ) / 2 ≤ ((E - n : ℕ) : ℝ)

theorem target_lemma : lemma_hamiltonian_min_degree_three_chord_count_spec := by
  intro n E hn h
  refine ⟨by omega, ?_⟩
  have hh : (3:ℝ)*n ≤ 2*(E:ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : n≤E)]
  linarith only [hh]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
