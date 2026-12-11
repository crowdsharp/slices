import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b35-erdos-moser-mod4-admissible-classes/ (exclude .lake/) -/


namespace SharpBounds

/-- Mod-4 Parity Filter: Number of Residue Classes m (mod 4) Compatible With ∑_{j=1}^{m−1} j^k = m^k (k ≥ 1) (`#{r in ZMod 4 : exists m >= 2, m % 4 = r and (sum_{j=1}^{m-1} j^k) % 2 = (m^k) % 2} = C = 2  ({0, 3})`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.range 4).filter (fun r => (((Finset.Ico 1 (r + 4)).sum (fun j => j)) % 2 = ((r + 4) % 2)))).card : ℝ) = C

theorem target_bound : target_pred (2) := by
  have h : ((Finset.range 4).filter (fun r =>
      ((Finset.Ico 1 (r + 4)).sum (fun j : ℕ => j)) % 2 = (r + 4) % 2)).card = 2 := by
    decide +kernel
  unfold target_pred
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
