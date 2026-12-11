import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Intersecting Upward-Closed Pairwise-Disjoint Complement Cap (|𝒜| ≤ C · 2^n for Pairwise-Intersecting 𝒜) (`intersecting-monotone-family-density-cap`):
    Exact sharp density bound C = 1/2 on any intersecting family of subsets of an n-element universe. -/
def IntersectingMonotoneFamilyDensityCapBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Finset (Fin n))),
    1 ≤ n →
    (∀ S T : Finset (Fin n), S ∈ A → T ∈ A → (S ∩ T).Nonempty) →
    (A.card : ℝ) ≤ C * ((2 : ℝ) ^ n)

end SharpBounds

namespace SharpBounds
theorem target_bound : IntersectingMonotoneFamilyDensityCapBound (1/2) := by
  intro n A hn hh
  have h : (A : Set (Finset (Fin n))).Intersecting := by
    intro s hs t ht dis
    obtain ⟨i,hi⟩ := hh s t hs ht
    exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
  have hc : 2*A.card ≤ 2^n := by simpa using h.card_le
  have h' : (2:ℝ)*A.card ≤ 2^n := by exact_mod_cast hc
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
