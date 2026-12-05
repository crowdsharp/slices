/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-hilbert10-lagrange-nonneg-4sq/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.SumFourSquares
namespace SharpBounds

/-- Airtight Mathlib-bound spec: an integer `x : ℤ` is nonnegative iff it is a sum of 4 integer
    squares (`C = 4` variables per unknown, reducing Hilbert's 10th over `ℕ` to `ℤ`). -/
def B24Hilbert10LagrangeNonneg4sqBound (C : ℝ) : Prop :=
  C = 4 ∧ ∀ x : ℤ, 0 ≤ x ↔ ∃ a b c d : ℤ, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24Hilbert10LagrangeNonneg4sqBound (4 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares x.toNat
    refine ⟨a,b,c,d, ?_⟩
    have hh : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 = (x.toNat : ℤ) := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hx] at hh
    exact hh.symm
  · rintro ⟨a,b,c,d,rfl⟩
    positivity

#print axioms SharpBounds.target_bound
