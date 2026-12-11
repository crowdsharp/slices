/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_even_index_fibonacci_sum_eq_odd_minus_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_even_index_fibonacci_sum_eq_odd_minus_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-even-index-fibonacci-sum-eq-odd-minus-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-even-index-fibonacci-sum-eq-odd-minus-one/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Even-Index Fibonacci Telescoping Sum (∑_{i=1}^m F_{2i} + 1 = F_{2m+1} for All m ≥ 1) (`lemma-even-index-fibonacci-sum-eq-odd-minus-one`): Proves that 1 plus the sum of the first m even-indexed Fibonacci numbers equals F_{2m+1}, ensuring no non-consecutive subset of {F₂, …, F_{2m}} can reach F_{2m+1}. -/
def lemma_even_index_fibonacci_sum_eq_odd_minus_one_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, Nat.fib (2 * i) + 1 = Nat.fib (2 * m + 1)




theorem target_lemma : lemma_even_index_fibonacci_sum_eq_odd_minus_one_spec := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      norm_num [Nat.fib_add_two (n := 1)]
    · have hi := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega)]
      have he : 2*(n+1) = (2*n+1)+1 := by omega
      have hf : 2*(n+1)+1 = (2*n+1)+2 := by omega
      rw [hf,Nat.fib_add_two, ← he]
      omega

#print axioms target_lemma

end CrowdSharp.Lemmas
