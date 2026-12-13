import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b345-binom-sq-k3-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Weighted Squared Binomial Σ k^3 C(32, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (32 + 1), ((k : ℝ) ^ 3) * (((Nat.choose 32 k) : ℝ) ^ 2))

theorem target_bound : target_pred (7863877456600891342848) := by
  have h : (∑ k ∈ Finset.range (32 + 1), k ^ 3 * (Nat.choose 32 k) ^ 2) = 7863877456600891342848 := by
    decide +kernel
  unfold target_pred
  exact_mod_cast h.ge

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
