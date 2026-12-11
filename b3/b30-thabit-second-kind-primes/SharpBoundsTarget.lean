import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b30-thabit-second-kind-primes/ (exclude .lake/) -/


namespace SharpBounds

/-- Largest Lean-certified index `n ≥ C` for which `3 · 2^n + 1` is prime (`n = 12` gives `12289`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ C ≤ (n : ℝ) ∧ Nat.Prime (3 * 2 ^ n + 1)

private theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5) (factorization := [(2,41),(3,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

theorem target_bound : target_pred (41) := by
  refine ⟨41, by norm_num, by norm_num, ?_⟩
  exact prime_6597069766657

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
