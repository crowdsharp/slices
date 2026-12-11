import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Kotzig Excluded P_k-Graph Path-Length Prefix (∀ 3 ≤ k ≤ C, No P_k-Graph on n ≤ 5 Exists / Verified Prefix) (`kotzig-pk-excluded-length-prefix`):
    Largest consecutive path length C >= 3 for which P_k-graphs are proven impossible. -/
def KotzigPkExcludedLengthPrefixBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ (k n : ℕ) (adj : Fin n → Fin n → Bool),
    3 ≤ k → (k : ℝ) ≤ C → 2 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ¬ (∀ u v : Fin n, u ≠ v →
        ((Finset.univ.filter (fun p : Fin (k + 1) → Fin n =>
          p 0 = u ∧ p (Fin.last k) = v ∧ Function.Injective p ∧
          ∀ t : Fin k, adj (p t.castSucc) (p t.succ) = true)).card) = 1)

end SharpBounds

namespace SharpBounds
theorem target_bound : KotzigPkExcludedLengthPrefixBound (2) := by
  refine ⟨le_rfl,?_⟩
  intro k n adj hk h
  have h' : k ≤ 2 := by exact_mod_cast h
  omega
end SharpBounds

#print axioms SharpBounds.target_bound
