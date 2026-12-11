/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-euler-pentagonal-recurrence-step`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-euler-pentagonal-recurrence-step/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Euler's Generalized Pentagonal Number Identity (P(−k) − P(k) = k and P(k + 1) − P(−k) = 2k + 1) (`summit-w7-euler-pentagonal-recurrence-step`):
    Exact spacing laws for Euler's generalized pentagonal exponents ω(k) = k(3k − 1)/2 (k ∈ ℤ) governing the pentagonal number theorem ∏(1 − q^n) = ∑ (−1)^k q^{ω(k)}. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-euler-pentagonal-recurrence-step/`. -/
def target_conjecture : Prop :=
  ∀ (k : ℤ), ((-k) * (3 * (-k) - 1) - k * (3 * k - 1) = 2 * k) ∧
             ((k + 1) * (3 * (k + 1) - 1) - (-k) * (3 * (-k) - 1) = 2 * (2 * k + 1))

theorem target_theorem : target_conjecture  := by
  intro k
  constructor <;> ring

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
