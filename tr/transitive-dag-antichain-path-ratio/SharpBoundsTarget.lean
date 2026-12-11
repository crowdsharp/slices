import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Transitive Acyclic Digraph Path-Cover Lower Ratio vs. Antichain Width (π(D) / α(D) ≥ C = 1) (`transitive-dag-antichain-path-ratio`):
    Exact lower ratio C = 1 bounding path-cover size below by antichain size in transitive digraphs. -/
def TransitiveDagAntichainPathRatioBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (arc : Fin n → Fin n → Bool) (I : Finset (Fin n)) (part : Fin k → Finset (Fin n)),
    1 ≤ I.card →
    (∀ u ∈ I, ∀ v ∈ I, u ≠ v → arc u v = false ∧ arc v u = false) →
    (∀ u ∈ I, ∃ r : Fin k, u ∈ part r) →
    (∀ r : Fin k, ∀ u ∈ part r, ∀ v ∈ part r, u ≠ v → arc u v = true ∨ arc v u = true) →
    C * (I.card : ℝ) ≤ (k : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : TransitiveDagAntichainPathRatioBound (1) := by
  intro n k arc I part _ anti cover comparable
  classical
  choose f hf using fun u : I => cover u u.property
  have inj : Function.Injective f := by
    intro x y eqn
    by_contra notEq
    have ne : x.val≠y.val := fun e => notEq (Subtype.ext e)
    have noArc := anti _ x.property _ y.property ne
    have edges := comparable (f x) _ (hf x) _ (eqn ▸ hf y) ne
    rcases edges with h|h <;> simp_all
  have bound := Fintype.card_le_of_injective f inj
  rw [one_mul]
  exact_mod_cast (show I.card≤k by simpa using bound)
end SharpBounds

#print axioms SharpBounds.target_bound
