/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b61-mangoldt-sum-log-n/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace SharpBounds

/-- Von Mangoldt divisor sum identity: `∑_{d | n} Λ(d) ≥ C * log n` for all `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    C * Real.log (n : ℝ) ≤ ∑ d ∈ Nat.divisors n, ArithmeticFunction.vonMangoldt d

theorem target_bound : target_pred 1 := by
  intro n _
  rw [ArithmeticFunction.vonMangoldt_sum, one_mul]

#print axioms target_bound

end SharpBounds
