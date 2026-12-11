import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 8-Bit Digest Unconditional Pigeonhole Collision Query Threshold (q ≥ C Guarantees Collision) (`hash-8bit-pigeonhole-collision-threshold`):
    Smallest query threshold C ≥ 257 forcing a collision on every function Fin q → Fin 256 for q ≥ C. -/
def Hash8BitPigeonholeCollisionBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (q : ℕ), C ≤ (q : ℝ) →
    ∀ H : Fin q → Fin 256,
      ∃ i j : Fin q, i ≠ j ∧ H i = H j

end SharpBounds

namespace SharpBounds
theorem target_bound : Hash8BitPigeonholeCollisionBound (257) := by
  refine ⟨by norm_num,?_⟩
  intro q h H
  by_contra! fail
  have inj : Function.Injective H := by intro i j eq; by_contra ne; exact fail i j ne eq
  have small : q≤256 := by simpa using Fintype.card_le_of_injective H inj
  have large : 257≤q := by exact_mod_cast h
  omega
end SharpBounds

#print axioms SharpBounds.target_bound
