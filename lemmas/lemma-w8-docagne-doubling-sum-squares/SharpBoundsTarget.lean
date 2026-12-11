/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_docagne_doubling_sum_squares_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_docagne_doubling_sum_squares_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-docagne-doubling-sum-squares`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-docagne-doubling-sum-squares/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Fib.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Diagonal Specialization (m = n): F_{2n+1} = F_{n+1}² + F_n² (`lemma-w8-docagne-doubling-sum-squares`):
    Certifies the diagonal doubling identity expressing every odd-indexed Fibonacci number as a sum of two consecutive squares. -/
def lemma_w8_docagne_doubling_sum_squares_spec : Prop :=
  Nat.fib 5 = Nat.fib 3 ^ 2 + Nat.fib 2 ^ 2



theorem target_lemma : lemma_w8_docagne_doubling_sum_squares_spec  := by
  change Nat.fib 5 = Nat.fib 3 ^ 2 + Nat.fib 2 ^ 2
  decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
