import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-quadratic-residue-density-p47/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-quadratic-residue-density-p47` — Algebraic & Multiplicative NT · Quadratic Residues):
    Nonzero Quadratic Residue Density Modulo Prime p = 47 (Exact = 46/94).
    Exact nonzero quadratic-residue fraction (p−1)/(2p) = 23/47 modulo prime p = 47, strictly below 1/2. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 46).filter (fun r : ℕ => ∃ x ∈ Finset.Icc 1 46, (x * x) % 47 = r)).card : ℝ) ≤
    C * (47 : ℝ)

set_option maxRecDepth 8192

theorem target_bound : target_pred (23/47) := by
  classical
  unfold target_pred
  let squares : Finset ℕ := (Finset.Icc 1 46).image (fun x : ℕ => (x*x) % 47)
  have hs : ((Finset.Icc 1 46).filter
        (fun r : ℕ => ∃ x ∈ Finset.Icc 1 46, (x*x) % 47 = r)) =
      (Finset.Icc 1 46).filter (fun r => r ∈ squares) := by
    ext r
    simp only [Finset.mem_filter, squares, Finset.mem_image]
  rw [hs]
  have hcount : ((Finset.Icc 1 46).filter (fun r => r ∈ squares)).card = 23 :=
    of_decide_eq_true (by rfl)
  rw [hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
