/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-short-p2-elem-semiprime-2x/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Bertrand
namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every integer `n ≥ N₀`, the interval `(n, 2n]` contains a
    semiprime `2 * p` with `p` prime (`N₀ = 4` exact). -/
def B24ShortP2ElemSemiprime2xBound (N₀ : ℝ) : Prop :=
  ∀ n : ℕ, N₀ ≤ (n : ℝ) → ∃ p : ℕ, p.Prime ∧ n < 2 * p ∧ 2 * p ≤ 2 * n

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24ShortP2ElemSemiprime2xBound (4 : ℝ) := by
  intro n hn
  have hn4 : 4 ≤ n := by exact_mod_cast hn
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

#print axioms SharpBounds.target_bound
