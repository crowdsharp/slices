/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-fermat-little-prime-power-step`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-fermat-little-prime-power-step/ (exclude .lake/) -/

import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Fermat's Little Theorem & Freshman's Dream ((a + b)^p ≡ a^p + b^p mod p for All Primes p) (`summit-w7-fermat-little-prime-power-step`):
    For every prime p and all integers a, b, p divides every interior binomial coefficient C(p, k) (1 ≤ k ≤ p − 1), yielding (a + b)^p = a^p + b^p in ZMod p and Fermat's a^p = a. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-fermat-little-prime-power-step/`. -/
def target_conjecture : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (a : ZMod p), a ^ p = a

theorem target_theorem : target_conjecture := by
  intro p hp a
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  exact ZMod.pow_card a

#print axioms target_theorem

end SharpBounds.Summits
