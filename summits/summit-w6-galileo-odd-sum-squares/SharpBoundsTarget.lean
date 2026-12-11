/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-galileo-odd-sum-squares`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-galileo-odd-sum-squares/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Galileo's Law of Odd Numbers (∑_{k=0}^{n−1} (2k + 1) = n² for All n ∈ ℕ) (`summit-w6-galileo-odd-sum-squares`):
    Exact gnomon decomposition of every perfect square into consecutive odd integers ∑_{k=0}^{n−1} (2k + 1) = n². 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-galileo-odd-sum-squares/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2

private theorem odd_sum (n : ℕ) : (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem target_theorem : target_conjecture := odd_sum

#print axioms target_theorem

end SharpBounds.Summits
