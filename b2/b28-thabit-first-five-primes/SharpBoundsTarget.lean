import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b28-thabit-first-five-primes/ (exclude .lake/) -/


namespace SharpBounds

/-- Largest exponent `n ≥ C` certified in Lean 4 for which the Thābit number `3 · 2^n - 1` is prime
    (`n = 11` gives `3 · 2^{11} - 1 = 6143`, higher exponents `n = 18, 30, ...` advance the record). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, C ≤ (n : ℝ) ∧ Nat.Prime (3 * 2 ^ n - 1)

private theorem prime_20919967 : Nat.Prime 20919967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3) (factorization := [(2,1),(3,1),(1627,1),(2143,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_502079209 : Nat.Prime 502079209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 19) (factorization := [(2,3),(3,1),(20919967,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_20919967
  · decide +kernel

private theorem prime_26388279066623 : Nat.Prime 26388279066623 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5) (factorization := [(2,1),(11,1),(2389,1),(502079209,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_502079209
  · decide +kernel

theorem target_bound : target_pred (43) := by
  refine ⟨43, by norm_num, ?_⟩
  exact prime_26388279066623

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
