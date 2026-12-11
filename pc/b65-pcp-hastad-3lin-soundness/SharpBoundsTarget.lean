import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pc/b65-pcp-hastad-3lin-soundness/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Fraction of assignments in `Bool³` satisfying `x ⊕ y ⊕ z = b` is exactly `1/2 ≤ C` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ b : Bool,
    ((((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun t => xor (xor t.1 t.2.1) t.2.2 = b)).card : ℝ) / 8) ≤ C

theorem target_bound : target_pred (1/2) := by
  intro b
  have hcard : ((Finset.univ : Finset (Bool × Bool × Bool)).filter
    (fun t => xor (xor t.1 t.2.1) t.2.2 = b)).card = 4 := by cases b <;> decide
  rw [hcard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
