import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b35-thabit-ibn-qurra-amicable-min-exp-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Exponent n ≥ 2 Where Thabit ibn Qurra's Prime Triple (3·2^{n−1}−1, 3·2^n−1, 9·2^{2n−1}−1) Consists of Three Primes (`min {n >= 2 : Prime (3*2^(n-1)-1) and Prime (3*2^n-1) and Prime (9*2^(2*n-1)-1)} = C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → (n : ℝ) < C → ¬ (Nat.Prime (3 * 2 ^ (n - 1) - 1) ∧ Nat.Prime (3 * 2 ^ n - 1) ∧ Nat.Prime (9 * 2 ^ (2 * n - 1) - 1))) ∧ ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) ≤ C ∧ Nat.Prime (3 * 2 ^ (n - 1) - 1) ∧ Nat.Prime (3 * 2 ^ n - 1) ∧ Nat.Prime (9 * 2 ^ (2 * n - 1) - 1)

theorem target_bound : target_pred (2) := by
  refine ⟨?_, ⟨2, by norm_num⟩⟩
  intro n hn hlt
  exact False.elim ((not_lt_of_ge (by exact_mod_cast hn : (2 : ℝ) ≤ n)) hlt)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
