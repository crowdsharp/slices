import Mathlib.Data.Nat.Fib.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_lucas_fib_sq_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_lucas_fib_sq_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-lucas-fib-sq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-lucas-fib-sq/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Lucas-Fibonacci Doubling Identity F_{2n} = F_n · (F_{n-1} + F_{n+1}). -/
noncomputable def lemma_w2_comb_lucas_fib_sq_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.fib (2 * n) = Nat.fib n * (Nat.fib (n - 1) + Nat.fib (n + 1))

theorem target_lemma : lemma_w2_comb_lucas_fib_sq_spec := by
  intro n hn
  have he : n-1+2 = n+1 := by omega
  have hf : Nat.fib (n+1) = Nat.fib (n-1) + Nat.fib n := by
    calc
      _ = Nat.fib (n-1+2) := congrArg Nat.fib he.symm
      _ = _ := by rw [Nat.fib_add_two,Nat.sub_add_cancel hn]
  rw [Nat.fib_two_mul]
  congr 1
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
