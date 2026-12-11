/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mv/b40-mv-large-sieve-q10-n100-factor/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Normalized Montgomery–Vaughan Factor (N − 1 + Q²) / N at (N, Q) = (100, 10) ≤ C (`max_{1 <= Q <= 10} (100 - 1 + Q^2) / 100 <= C  (2 -> sharp 199/100 = 1.99)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ Q ∈ Finset.Icc 1 10, ((99 + Q ^ 2 : ℕ) : ℝ) / 100 ≤ C

theorem target_bound : target_pred (199/100) := by
  intro Q hQ
  have h := (Finset.mem_Icc.mp hQ).2
  have hp : Q ^ 2 ≤ 100 := Nat.pow_le_pow_left h 2
  have hz : 99 + Q^2 ≤ 199 := by omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz) (by norm_num)

#print axioms target_bound

end SharpBounds
