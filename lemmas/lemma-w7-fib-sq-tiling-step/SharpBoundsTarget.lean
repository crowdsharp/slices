/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_fib_sq_tiling_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_fib_sq_tiling_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-fib-sq-tiling-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-fib-sq-tiling-step/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Golden-Rectangle Algebraic Step F_n F_{n+1} + F_{n+1}² = F_{n+1} F_{n+2} (`lemma-w7-fib-sq-tiling-step`):
    Certifies the inductive rectangle-gluing step for Fibonacci squares. -/
def lemma_w7_fib_sq_tiling_step_spec : Prop :=
  ∀ (n : ℕ), Nat.fib n * Nat.fib (n + 1) + (Nat.fib (n + 1)) ^ 2 = Nat.fib (n + 1) * Nat.fib (n + 2)

private theorem fib_square_step (n : ℕ) :
    Nat.fib n * Nat.fib (n + 1) + (Nat.fib (n + 1)) ^ 2 =
      Nat.fib (n + 1) * Nat.fib (n + 2) := by
  rw [Nat.fib_add_two (n := n)]
  ring

theorem target_lemma : lemma_w7_fib_sq_tiling_step_spec := fib_square_step

#print axioms target_lemma

end CrowdSharp.Lemmas
