import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_fib_sq_sum_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_fib_sq_sum_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-fib-sq-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-fib-sq-sum/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Sum of Squares of Fibonacci Numbers ∑_{k=0}^n F_k² = F_n F_{n+1}. -/
noncomputable def lemma_w2_comb_fib_sq_sum_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.fib k) ^ 2 = Nat.fib n * Nat.fib (n + 1)

theorem target_lemma : lemma_w2_comb_fib_sq_sum_spec := by
  intro n
  induction n with
  | zero => norm_num [Finset.sum_range_one]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,show n+1+1=n+2 by omega,Nat.fib_add_two]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
