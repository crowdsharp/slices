/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_cassini_fibonacci_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_cassini_fibonacci_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-cassini-fibonacci-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-cassini-fibonacci-identity/ (exclude .lake/) -/

import Mathlib.Data.Int.Fib.Lemmas

namespace CrowdSharp.Lemmas

/-- Cassini's Fibonacci Identity: F_{n+1} F_{n-1} - F_n² = (-1)^n -/
noncomputable def lemma_cassini_fibonacci_identity_spec : Prop :=
  ∀ n : ℕ, (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1)

theorem target_lemma : lemma_cassini_fibonacci_identity_spec := by
  intro n
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (↑(n + 1 : ℕ) : ℤ)
  have hs : (↑(n + 1 : ℕ) : ℤ) + 1 = (↑(n + 2 : ℕ) : ℤ) := by omega
  have hp : (↑(n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [hs, hp] at h
  simpa only [Int.fib_natCast, Int.natAbs_natCast] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
