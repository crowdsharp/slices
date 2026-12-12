/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b172-farey-length-n17/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

private theorem farey_order_seventeen : 1 + ∑ k ∈ Finset.Icc 1 17, Nat.totient k = 97 := by
  decide +kernel

namespace SharpBounds

/-- Farey Sequence Length |F_17| (order N = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 + ∑ k ∈ Finset.Icc 1 17, Nat.totient k : ℕ) : ℝ)

theorem target_bound : target_pred (97 : ℝ) := by
  unfold target_pred
  rw [farey_order_seventeen]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
