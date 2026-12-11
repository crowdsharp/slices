import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kr/b78-kripke-s4-preorders-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of reflexive relations on `Fin 2` (all are transitive, i.e., S4 frames): `4 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Fin 2 × Fin 2 → Bool),
    (∀ r, r ∈ S ↔ r (0, 0) = true ∧ r (1, 1) = true) → C ≤ (S.card : ℝ)

theorem target_bound : target_pred (4) := by
  intro S h
  let T := (Finset.univ : Finset (Fin 2 × Fin 2 → Bool)).filter
    (fun r => r (0, 0) = true ∧ r (1, 1) = true)
  have heq : S = T := by
    ext r
    exact (h r).trans (by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and])
  have hcount : T.card = 4 := by decide
  rw [heq, hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
