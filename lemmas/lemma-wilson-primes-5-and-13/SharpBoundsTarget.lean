import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Explicit Certification of the First Two Wilson Primes: 5² ∣ 4! + 1 and 13² ∣ 12! + 1 (`lemma-wilson-primes-5-and-13`):
    Certifies directly that p = 5 (25 ∣ 25) and p = 13 (169 ∣ 479,001,601) are Wilson primes. -/
def lemma_wilson_primes_5_and_13_spec : Prop :=
  Nat.Prime 5 ∧ (5 ^ 2) ∣ (Nat.factorial 4 + 1) ∧
  Nat.Prime 13 ∧ (13 ^ 2) ∣ (Nat.factorial 12 + 1)

theorem target_lemma : lemma_wilson_primes_5_and_13_spec := by
  norm_num [lemma_wilson_primes_5_and_13_spec, Nat.factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
