/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-hockey-stick-binomial-identity`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-hockey-stick-binomial-identity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Hockey-Stick Binomial Identity (∑_{k=r}^n C(k, r) = C(n + 1, r + 1) for All n, r ∈ ℕ) (`summit-w6-hockey-stick-binomial-identity`):
    The Pascal-triangle telescoping identity ∑_{k=0}^n C(k, r) = C(n + 1, r + 1), encoding both simplicial numbers and lattice-path decompositions for all n, r ∈ ℕ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-hockey-stick-binomial-identity/`. -/
def target_conjecture : Prop :=
  ∀ n r : ℕ, (∑ k ∈ Finset.range (n + 1), Nat.choose k r) = Nat.choose (n + 1) (r + 1)

private theorem hockey_stick (n r : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Nat.choose k r) = Nat.choose (n + 1) (r + 1) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    cases r <;> simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    exact Nat.add_comm _ _

theorem target_theorem : target_conjecture := hockey_stick

#print axioms target_theorem

end SharpBounds.Summits
