import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bu/b59-burnside-necklace-n6-k2/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Burnside Binary Necklace Count of length `6`:
    `C ≤ (1/6) ∑_{k=0}^{6-1} |{w : ZMod 6 → Bool // ∀ i, w (i + k) = w i}|`. -/
def target_pred (C : ℝ) : Prop :=
  C * (6 : ℝ) ≤
    ((∑ k : ZMod 6, (Finset.univ.filter (fun w : ZMod 6 → Bool => ∀ i : ZMod 6, w (i + k) = w i)).card : ℕ) : ℝ)

theorem target_bound : target_pred (14) := by
  unfold target_pred
  have h : (∑ k : ZMod 6, (Finset.univ.filter (fun w : ZMod 6 → Bool =>
     ∀ i : ZMod 6, w (i + k) = w i)).card) = 84 := by decide
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
