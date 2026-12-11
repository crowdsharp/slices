/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-wilson-inverse-pairing-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-wilson-inverse-pairing-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Wilson's Theorem ((p − 1)! ≡ −1 mod p for Every Prime p) (`summit-w7-wilson-inverse-pairing-identity`):
    For every prime p, pairing every element a ∈ {2, ..., p − 2} with its distinct multiplicative inverse a⁻¹ mod p collapses (p − 1)! ≡ 1 · (−1) = −1 (mod p). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-wilson-inverse-pairing-identity/`. -/
def target_conjecture : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1



theorem target_theorem : target_conjecture  := by
  intro p _
  exact ZMod.wilsons_lemma p

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
