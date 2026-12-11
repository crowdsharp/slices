/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-bezout-gcd-linear-combination`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-bezout-gcd-linear-combination/ (exclude .lake/) -/

import Mathlib.Data.Int.GCD

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Bézout's Identity for Integers (∃ x y : ℤ, a x + b y = gcd(a, b)) (`summit-w8-bezout-gcd-linear-combination`):
    Classical fundamental theorem of Euclidean arithmetic: for all natural numbers a, b, their greatest common divisor gcd(a, b) is an integer linear combination a x + b y, dividing every integer combination of a and b. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-bezout-gcd-linear-combination/`. -/
def target_conjecture : Prop :=
  ∀ (a b : ℕ), ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = (Nat.gcd a b : ℤ)

theorem target_theorem : target_conjecture := by
  intro a b
  exact ⟨Nat.gcdA a b, Nat.gcdB a b, (Nat.gcd_eq_gcd_ab a b).symm⟩

#print axioms target_theorem

end SharpBounds.Summits
