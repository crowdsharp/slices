/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-zeckendorf-alternating-fibonacci-sums-all-m`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-zeckendorf-alternating-fibonacci-sums-all-m/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Zeckendorf Alternating-Index Fibonacci Telescoping Identities (∑_{i=1}^m F_{2i−1} = F_{2m} & ∑_{i=1}^m F_{2i} = F_{2m+1} − 1) (`summit-zeckendorf-alternating-fibonacci-sums-all-m`):
    Every maximal non-consecutive Fibonacci subset sum below F_N is bounded by F_N − 1 because even-indexed Fibonacci numbers telescope to F_{2m+1} − 1 and odd-indexed Fibonacci numbers telescope to F_{2m} — the structural engine of Zeckendorf's Uniqueness Theorem!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-zeckendorf-alternating-fibonacci-sums-all-m/`. -/
def target_conjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∑ i ∈ Finset.Icc 1 m, Nat.fib (2 * i - 1) = Nat.fib (2 * m)) ∧
    (∑ i ∈ Finset.Icc 1 m, Nat.fib (2 * i) + 1 = Nat.fib (2 * m + 1))

private def lemma_odd_index_fibonacci_sum_eq_even_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, Nat.fib (2 * i - 1) = Nat.fib (2 * m)




private theorem fibOdd : lemma_odd_index_fibonacci_sum_eq_even_spec := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      norm_num [Nat.fib_add_two (n := 1)]
    · have hi := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), hi]
      have he : 2*(n+1)-1 = 2*n+1 := by omega
      have hf : 2*(n+1) = 2*n+2 := by omega
      rw [he,hf,Nat.fib_add_two] <;> omega


private def lemma_even_index_fibonacci_sum_eq_odd_minus_one_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, Nat.fib (2 * i) + 1 = Nat.fib (2 * m + 1)




private theorem fibEven : lemma_even_index_fibonacci_sum_eq_odd_minus_one_spec := by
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



theorem target_theorem : target_conjecture := by
  intro m hm
  exact ⟨fibOdd m hm, fibEven m hm⟩

#print axioms target_theorem

end SharpBounds
