/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b21-prime-gap-bertrand-elem/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `n : ℕ`, `p_{n+1} < C * p_n` (Bertrand's postulate: `C = 2`). -/
def B21PrimeGapBertrandElemBound (C : ℝ) : Prop :=
  ∀ n : ℕ, (Nat.nth Nat.Prime (n + 1) : ℝ) < C * (Nat.nth Nat.Prime n : ℝ)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B21PrimeGapBertrandElemBound (2 : ℝ) := by
  intro n
  have hn := Nat.prime_nth_prime n
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn.ne_zero
  have hnth : Nat.nth Nat.Prime (n + 1) ≤ p := by
    by_contra! hc
    exact (not_le_of_gt hlo) (Nat.le_nth_of_lt_nth_succ hc hp)
  have hp2 : p < 2 * Nat.nth Nat.Prime n := by
    have hh := hn.two_le
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  exact_mod_cast (lt_of_le_of_lt hnth hp2)

#print axioms SharpBounds.target_bound
