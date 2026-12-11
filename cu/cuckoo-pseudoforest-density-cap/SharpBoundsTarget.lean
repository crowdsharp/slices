import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Cuckoo Hashing Maximum 1-Out-Orientable Load Factor (m / n ≤ C, Sharp Pseudoforest Ceiling C = 1) (`cuckoo-pseudoforest-density-cap`):
    Smallest universal constant C ≥ 1 such that any collision-free 2-choice Cuckoo placement of m keys into n buckets satisfies m ≤ C · n. -/
def CuckooPseudoforestDensityBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n m : ℕ), 1 ≤ n →
    ∀ (h1 h2 slot : Fin m → Fin n),
      Function.Injective slot →
      (∀ e : Fin m, slot e = h1 e ∨ slot e = h2 e) →
      (m : ℝ) ≤ C * (n : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : CuckooPseudoforestDensityBound (1) := by
  refine ⟨by norm_num,?_⟩
  intro n m hn h1 h2 slot inj _
  simpa using (show (m:ℝ)≤n by exact_mod_cast (show m≤n by simpa using Fintype.card_le_of_injective slot inj))
end SharpBounds

#print axioms SharpBounds.target_bound
