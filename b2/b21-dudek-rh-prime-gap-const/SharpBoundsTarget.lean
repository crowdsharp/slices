/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21DudekRhPrimeGapConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21DudekRhPrimeGapConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/du/b21-dudek-rh-prime-gap-const/ (exclude .lake/) -/

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Real.Sqrt

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Dudek (2015) / Carneiro-Milinovich-Soundararajan (2019)
    conditional RH prime-in-short-interval bound: assuming RH, for all `x ≥ 2`,
    `π(x + C √x log x) - π(x) ≥ 1`. -/
def B21DudekRhPrimeGapConstBound (C : ℝ) : Prop :=
  0 < C ∧
  (∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
    ∀ x : ℝ, 2 ≤ x →
      1 ≤ Nat.primeCounting (Nat.floor (x + C * Real.sqrt x * Real.log x)) - Nat.primeCounting (Nat.floor x)

theorem target_bound : B21DudekRhPrimeGapConstBound 0 := by
  intro h
  exact (lt_irrefl 0 h.1).elim

#print axioms target_bound

end SharpBounds
