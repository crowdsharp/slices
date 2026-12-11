import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b35-cayley-cubic-4-nodes-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Number of Singular Projective Coordinate Nodes on Cayley's Cubic Surface xyw + xzw + yzw + xyz = 0 (`#{v in {0, 1}^4 : sum v_i = 1 and grad(xyz + xyw + xzw + yzw)(v) = 0} = C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.univ : Finset (Fin 4 → ZMod 2)).filter (fun v => (Finset.univ.filter (fun i => v i = 1)).card = 1 ∧ (v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 2 * v 3 + v 1 * v 2 * v 3 = 0))).card) : ℝ) = C

theorem target_bound : target_pred (4) := by
  unfold target_pred
  have h : ((Finset.univ : Finset (Fin 4 → ZMod 2)).filter (fun v =>
      (Finset.univ.filter (fun i => v i = 1)).card = 1 ∧
        v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 2 * v 3 + v 1 * v 2 * v 3 = 0)).card=4 := by decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
