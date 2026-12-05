/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-fermat-goldbach-coprime/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Fermat
namespace SharpBounds

/-- Airtight Mathlib-bound spec: any two distinct Fermat numbers `F_m = 2^(2^m) + 1` and
    `F_n = 2^(2^n) + 1` (`m ≠ n`) are coprime (`gcd = 1`). -/
def B24FermatGoldbachCoprimeBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ m n : ℕ, m ≠ n → Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24FermatGoldbachCoprimeBound (1 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro m n h
  exact Nat.coprime_fermatNumber_fermatNumber h

#print axioms SharpBounds.target_bound
