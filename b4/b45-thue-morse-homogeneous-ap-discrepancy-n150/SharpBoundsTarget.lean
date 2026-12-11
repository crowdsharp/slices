/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b45-thue-morse-homogeneous-ap-discrepancy-n150/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Thue–Morse Homogeneous AP Discrepancy max_{d≥1, k·d≤150} |∑_{j=1}^k (−1)^{popcount(j·d)}| ≥ C (Newman d = 3 Peak 32) (`max_{1 <= d <= 75, 1 <= k <= 150/d} |sum_{j=1}^k (-1)^{popcount(j * d)}| >= C  (1 -> sharp 32 at d = 3, k = 50)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ d ∈ Finset.Icc 1 75, ∃ k ∈ Finset.Icc 1 (150 / d), C ≤ |((Finset.Icc 1 k).sum (fun j => ((-1 : ℝ) ^ (((Finset.Icc 0 8).filter (fun b => ((j * d) / 2 ^ b) % 2 = 1)).card))))|

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 32 := by
  unfold target_pred
  refine ⟨3, by decide, 50, by decide, ?_⟩
  have h : (∑ j ∈ Finset.Icc 1 50,
      (-1 : ℤ) ^ (((Finset.Icc 0 8).filter (fun b => ((j * 3) / 2 ^ b) % 2 = 1)).card)) = 32 := by
    decide +kernel
  have hr : (∑ j ∈ Finset.Icc 1 50,
      (-1 : ℝ) ^ (((Finset.Icc 0 8).filter (fun b => ((j * 3) / 2 ^ b) % 2 = 1)).card)) = 32 := by
    exact_mod_cast h
  rw [hr]
  norm_num

#print axioms target_bound

end SharpBounds
