/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_cassini_base_n0_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_cassini_base_n0_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-cassini-base-n0`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-cassini-base-n0/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Cassini Base Case at n = 0 (F₂ F₀ − F₁² = −1) (`lemma-w8-cassini-base-n0`):
    Certifies the n = 0 base case of Cassini's Fibonacci identity. -/
def lemma_w8_cassini_base_n0_spec : Prop :=
  (Nat.fib 2 : ℤ) * (Nat.fib 0 : ℤ) - (Nat.fib 1 : ℤ) ^ 2 = -1

theorem target_lemma : lemma_w8_cassini_base_n0_spec := by
  norm_num [lemma_w8_cassini_base_n0_spec, Nat.fib_add_two]

#print axioms target_lemma

end CrowdSharp.Lemmas
