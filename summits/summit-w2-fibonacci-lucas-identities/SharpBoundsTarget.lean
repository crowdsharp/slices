/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-w2-fibonacci-lucas-identities/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic

namespace SharpBounds

/-- Grand Problem Specification: Fibonacci F_n, Lucas L_n & Cassini–d'Ocagne Extremals Summit -/
noncomputable def target_conjecture : Prop :=
  ∀ n : ℕ, Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n

theorem target_theorem : target_conjecture := by
  intro n
  simpa only [Nat.add_comm] using (Nat.fib_add_two (n := n))

#print axioms target_theorem

end SharpBounds
