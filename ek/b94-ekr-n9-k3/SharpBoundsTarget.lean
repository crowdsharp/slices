import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ek/b94-ekr-n9-k3/ (exclude .lake/) -/


namespace SharpBounds

/-- Erdős–Ko–Rado Intersecting 3-Family on [9] ≥ C (Exact 28) (Star family maximum for 3-uniform intersecting families on 9 elements). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  2 * 3 ≤ 9 ∧
  C ≤ ((Finset.filter (fun s : Finset (Fin 9) => (0 : Fin 9) ∈ s) (Finset.powersetCard 3 Finset.univ)).card : ℝ)

theorem target_bound : target_pred (28) := by
  refine ⟨by norm_num, ?_⟩
  have h : (Finset.filter (fun s : Finset (Fin 9) => (0 : Fin 9) ∈ s)
      (Finset.powersetCard 3 Finset.univ)).card = 28 := by decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
