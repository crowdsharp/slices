import Mathlib.Data.Nat.Fib.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_fib_coprime_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_fib_coprime_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-fib-coprime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-fib-coprime/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Consecutive Fibonacci Numbers are Coprime: gcd(F_n, F_{n+1}) = 1. -/
noncomputable def lemma_w2_comb_fib_coprime_spec : Prop :=
  ∀ n : ℕ, Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))

theorem target_lemma : lemma_w2_comb_fib_coprime_spec := by
  exact Nat.fib_coprime_fib_succ

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
