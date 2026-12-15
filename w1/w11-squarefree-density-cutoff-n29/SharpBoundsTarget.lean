import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-squarefree-density-cutoff-n29/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-squarefree-density-cutoff-n29` — Multiplicative Number Theory · Squarefree Schnirelmann Density):
    Explicit Squarefree Integer Density Q(29) / 29 (= 18/29).
    Exact squarefree density Q(29)/29 = 18/29 = 18/29 (≈ 0.62069), sharpening the mod-4 sieve bound 3/4 toward 6/π². -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 29).filter Squarefree).card : ℝ) ≤ C * (29 : ℝ)

theorem target_bound : target_pred (18/29) := by
  unfold target_pred
  have hcount : ((Finset.Icc 1 29).filter Squarefree).card = 18 := by
    decide +kernel
  rw [hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
