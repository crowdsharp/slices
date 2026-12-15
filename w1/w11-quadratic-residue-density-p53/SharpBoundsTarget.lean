import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-quadratic-residue-density-p53/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-quadratic-residue-density-p53` — Algebraic & Multiplicative NT · Quadratic Residues):
    Nonzero Quadratic Residue Density Modulo Prime p = 53 (Exact = 52/106).
    Exact nonzero quadratic-residue fraction (p−1)/(2p) = 26/53 modulo prime p = 53, strictly below 1/2. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 52).filter (fun r : ℕ => ∃ x ∈ Finset.Icc 1 52, (x * x) % 53 = r)).card : ℝ) ≤
    C * (53 : ℝ)

set_option maxRecDepth 8192

theorem target_bound : target_pred (26/53) := by
  classical
  unfold target_pred
  let squares : Finset ℕ := (Finset.Icc 1 52).image (fun x : ℕ => (x*x) % 53)
  have hs : ((Finset.Icc 1 52).filter
        (fun r : ℕ => ∃ x ∈ Finset.Icc 1 52, (x*x) % 53 = r)) =
      (Finset.Icc 1 52).filter (fun r => r ∈ squares) := by
    ext r
    simp only [Finset.mem_filter, squares, Finset.mem_image]
  rw [hs]
  have hcount : ((Finset.Icc 1 52).filter (fun r => r ∈ squares)).card = 26 :=
    of_decide_eq_true (by rfl)
  rw [hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
