/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_divsum_D_le_nsq/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors

namespace CrowdSharp.Lemmas

/-- D(n) ≤ n² -/
noncomputable def lemma_w13_divsum_D_le_nsq_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((Nat.divisors k).card : ℝ) ≤ (n : ℝ) ^ 2

theorem target_lemma : lemma_w13_divsum_D_le_nsq_spec := by
  intro n
  calc
    (∑ k ∈ Finset.Icc 1 n, ((Nat.divisors k).card : ℝ)) ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) n, (n : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact_mod_cast (Nat.card_divisors_le_self k).trans (Finset.mem_Icc.mp hk).2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two]

#print axioms target_lemma

end CrowdSharp.Lemmas
