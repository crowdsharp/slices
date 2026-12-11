/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-catalan-segner-convolution`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-catalan-segner-convolution/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Catalan Growth Recurrence ((n + 2) C_{n+1} = 2 (2n + 1) C_n for All n ∈ ℕ) (`summit-w7-catalan-segner-convolution`):
    Exact linear recurrence for the Catalan numbers C_n = C(2n, n) / (n + 1), directly proving C_{n+1} < 4 C_n and C_n ~ 4^n / (√π n^{3/2}). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-catalan-segner-convolution/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n

theorem target_theorem : target_conjecture  := by
  intro n
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.succ_mul_centralBinom_succ n

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
