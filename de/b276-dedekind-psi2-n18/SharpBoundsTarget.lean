/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b276-dedekind-psi2-n18/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace SharpBounds

/-- Generalized Dedekind ψ_2(n) at n = 18 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((18 : ℝ) ^ 2 * ∏ p ∈ (18 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 2)))

theorem target_bound : target_pred 450 := by
  unfold target_pred
  have h : (Nat.primeFactors 18) = ({2, 3} : Finset ℕ) := by
    change Nat.primeFactors (2 * 3 ^ 2) = _
    rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 3)] <;> decide
  rw [h]
  norm_num [Finset.prod_insert]

#print axioms target_bound

end SharpBounds
