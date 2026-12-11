/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b277-dedekind-psi3-n12/ (exclude .lake/) -/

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

/-- Generalized Dedekind ψ_3(n) at n = 12 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((12 : ℝ) ^ 3 * ∏ p ∈ (12 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 3)))

theorem target_bound : target_pred 2016 := by
  unfold target_pred
  have h : (Nat.primeFactors 12) = ({2, 3} : Finset ℕ) := by
    change Nat.primeFactors (2 ^ 2 * 3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2), (by decide : Nat.Prime 3).primeFactors] <;> decide
  rw [h]
  norm_num [Finset.prod_insert]

#print axioms target_bound

end SharpBounds
