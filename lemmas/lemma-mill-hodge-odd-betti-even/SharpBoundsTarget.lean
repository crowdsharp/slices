import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hodge Symmetry Forces Every Odd Betti Number b_{2m+1} to Be Even
CrowdSharp Structural Lemma `lemma-mill-hodge-odd-betti-even` (Millennium Buildup — `summit-millennium-hodge-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-hodge-odd-betti-even`. -/
def mill_hodge_odd_betti_even : Prop :=
  ∀ (m : ℕ) (h : ℕ → ℕ → ℕ), (∀ p q, h p q = h q p) →
    Even (∑ p ∈ Finset.range (2 * m + 2), h p (2 * m + 1 - p))

theorem target_lemma : mill_hodge_odd_betti_even := by
  intro m h hsym
  let f : ℕ → ℕ := fun p => h p (2 * m + 1 - p)
  change Even (∑ p ∈ Finset.range (2 * m + 2), f p)
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have halves : (∑ p ∈ Finset.range (m + 1), f (m + 1 + p)) =
      ∑ p ∈ Finset.range (m + 1), f p := by
    calc
      _ = ∑ p ∈ Finset.range (m + 1), f ((m + 1) - 1 - p) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpm := Finset.mem_range.mp hp
        have hleft : 2 * m + 1 - (m + 1 + p) = (m + 1) - 1 - p := by omega
        have hright : 2 * m + 1 - ((m + 1) - 1 - p) = m + 1 + p := by omega
        simpa only [f, hleft, hright] using hsym (m + 1 + p) ((m + 1) - 1 - p)
      _ = _ := Finset.sum_range_reflect f (m + 1)
  rw [halves]
  exact ⟨_, rfl⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
