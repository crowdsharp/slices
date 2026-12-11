import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimal Unplaceable Cuckoo Core Key Threshold on 3 Buckets (m ≥ C Forces Cuckoo Failure on n = 3) (`cuckoo-n3-m4-bicyclic-collision-excess`):
    Smallest integer threshold C ≥ 4 such that for every m ≥ C and every h₁, h₂ : Fin m → Fin 3, no injective Cuckoo placement exists. -/
def CuckooN3BicyclicOverflowThreshold (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (m : ℕ), C ≤ (m : ℝ) →
    ∀ (h1 h2 : Fin m → Fin 3),
      ¬ ∃ slot : Fin m → Fin 3,
        Function.Injective slot ∧ ∀ e : Fin m, slot e = h1 e ∨ slot e = h2 e

end SharpBounds

namespace SharpBounds
theorem target_bound : CuckooN3BicyclicOverflowThreshold (4) := by
  refine ⟨by norm_num,?_⟩
  rintro m hm h1 h2 ⟨slot,inj,_⟩
  have sm : m≤3 := by simpa using Fintype.card_le_of_injective slot inj
  have rr : (m:ℝ)≤3 := by exact_mod_cast sm
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
