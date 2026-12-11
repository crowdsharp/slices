import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pe/b78-peirce-law-classical-valid/ (exclude .lake/) -/


namespace SharpBounds

/-- Peirce's law holds on all 4 classical `(P, Q) : Bool × Bool` valuations (`4 / 4 = 1 ≥ C`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Bool × Bool),
    (∀ pq, pq ∈ S ↔ ((!((!pq.1 || pq.2)) || pq.1) == false || pq.1 == true)) →
    C ≤ ((S.card : ℝ) / 4)

theorem target_bound : target_pred (1) := by
  intro S h
  have heq : S = Finset.univ := by
    ext q
    simp only [Finset.mem_univ, iff_true]
    rw [h]
    rcases q with ⟨p,q⟩
    cases p <;> cases q <;> decide
  have hcard : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [heq, hcard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
