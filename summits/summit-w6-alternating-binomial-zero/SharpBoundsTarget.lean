/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-alternating-binomial-zero`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-alternating-binomial-zero/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Inclusion–Exclusion Kernel: Alternating Binomial Sum ∑_{k=0}^n (−1)^k C(n, k) = 0 (n ≥ 1) (`summit-w6-alternating-binomial-zero`):
    The fundamental algebraic engine of Inclusion–Exclusion and Möbius inversion on the Boolean lattice: ∑_{k=0}^n (−1)^k C(n, k) = (1 − 1)^n = 0 for all n ≥ 1. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-alternating-binomial-zero/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) = 0



theorem target_theorem : target_conjecture  := by
  intro n hn
  exact Int.alternating_sum_range_choose_of_ne (by omega)

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
