/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-brahmagupta-fibonacci-two-square`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-brahmagupta-fibonacci-two-square/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Brahmagupta–Fibonacci Two-Square Identity ((a² + b²)(c² + d²) = (ac − bd)² + (ad + bc)²) (`summit-w7-brahmagupta-fibonacci-two-square`):
    Multiplicativity of the Gaussian-integer norm N(z w) = N(z) N(w) over any commutative ring: the product of two sums of two squares is itself a sum of two squares in two complementary ways. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-brahmagupta-fibonacci-two-square/`. -/
def target_conjecture : Prop :=
  ∀ (a b c d : ℝ), (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2

theorem target_theorem : target_conjecture  := by
  intro a b c d
  ring

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
