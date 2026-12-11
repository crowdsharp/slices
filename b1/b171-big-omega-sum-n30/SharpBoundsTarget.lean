/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b171-big-omega-sum-n30/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Prime Multiplicity ∑_{n≤30} Ω(n) (N = 30). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 30, (Nat.primeFactorsList n).length : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 59 := by
  unfold target_pred
  have h0 : (∑ j ∈ Finset.Icc 1 30, (Nat.primeFactorsList j).length) = 59 := by
    decide +kernel
  rw [h0]
  <;> norm_num

#print axioms target_bound

end SharpBounds
