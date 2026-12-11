/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-abel-summation-by-parts-finite`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-abel-summation-by-parts-finite/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Discrete Abel Summation by Parts (∑_{k=0}^{n−1} a_k (B_{k+1} − B_k) = a_{n−1} B_n − a_0 B_0 − ∑ (a_{k+1} − a_k) B_{k+1}) (`summit-w7-abel-summation-by-parts-finite`):
    Finite-difference analogue of integration by parts powering Dirichlet's test, Mertens's estimates, and analytic number theory. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-abel-summation-by-parts-finite/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (a B : ℕ → ℝ),
    (Finset.range n).sum (fun k => a k * (B (k + 1) - B k)) +
    (Finset.range n).sum (fun k => (a (k + 1) - a k) * B (k + 1)) =
    a n * B n - a 0 * B 0

theorem target_theorem : target_conjecture := by
  intro n a B
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    calc
      _ = ((Finset.range n).sum (fun k => a k * (B (k + 1) - B k)) +
            (Finset.range n).sum (fun k => (a (k + 1) - a k) * B (k + 1))) +
          (a (n + 1) * B (n + 1) - a n * B n) := by ring
      _ = _ := by rw [ih]; ring

#print axioms target_theorem

end SharpBounds.Summits
