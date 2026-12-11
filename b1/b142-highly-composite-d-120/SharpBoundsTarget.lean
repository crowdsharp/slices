/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b142-highly-composite-d-120/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Highly Composite Divisor Record d(120) (n = 120). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.divisors 120).card : ℕ) : ℝ)

private theorem divisor_count_prime_power (p e : ℕ) (hp : p.Prime) :
    (Nat.divisors (p ^ e)).card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

theorem target_bound : target_pred 16 := by
  unfold target_pred
  have h : (Nat.divisors 120).card = 16 := by
    rw [show (120 : ℕ) = 2 ^ 3 * (3 ^ 1 * (5 ^ 1)) from rfl]
    rw [Nat.Coprime.card_divisors_mul (m := 2 ^ 3)
      (n := 3 ^ 1 * (5 ^ 1)) (by decide)]
    rw [Nat.Coprime.card_divisors_mul (m := 3 ^ 1)
      (n := 5 ^ 1) (by decide)]
    simp only [divisor_count_prime_power 2 3 (by decide),
      divisor_count_prime_power 3 1 (by decide),
      divisor_count_prime_power 5 1 (by decide)] <;> norm_num
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
