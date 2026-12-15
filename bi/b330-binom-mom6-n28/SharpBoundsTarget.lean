import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b330-binom-mom6-n28/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 6th Moment M_6(28) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (28 + 1), ((k : ℝ) ^ 6) * ((Nat.choose 28 k) : ℝ))

theorem target_bound : target_pred (3218511723757568) := by
  have h : (∑ k ∈ Finset.range (28 + 1), k ^ 6 * Nat.choose 28 k) = 3218511723757568 := by
    decide +kernel
  unfold target_pred
  exact_mod_cast h.ge

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
