/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-brocard-erdos-prime-factor-log/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `n ≥ 1`, every prime divisor `p` of `n! + 1` satisfies
    `c * n < p` (exact elementary Euclid bound `c = 1`). -/
def B24BrocardErdosPrimeFactorLogBound (c : ℝ) : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ∣ Nat.factorial n + 1 → c * (n : ℝ) < (p : ℝ)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24BrocardErdosPrimeFactorLogBound (1 : ℝ) := by
  intro n p _ hp hd
  have hlt : n < p := by
    by_contra! hh
    have hf := Nat.dvd_factorial hp.pos hh
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hd hf
    exact hp.ne_one (Nat.dvd_one.mp h1)
  simpa only [one_mul] using (show (n : ℝ) < p by exact_mod_cast hlt)

#print axioms SharpBounds.target_bound
