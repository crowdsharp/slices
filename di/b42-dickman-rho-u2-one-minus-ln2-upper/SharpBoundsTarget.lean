import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b42-dickman-rho-u2-one-minus-ln2-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Second-Octave Dickman–de Bruijn Density ρ(2) = 1 − ln 2 ≤ C (`inf_{u = 2} (1 - ln(u)) <= C  (1/3 = 0.3333... -> sharp 1 - ln 2 = 0.30685282...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := 2
  (∑ j ∈ Finset.range 18, (1 : ℕ)) = 18 ∧
  (1 - Real.log u ≤ C)

theorem target_bound : target_pred (306852820/1000000000) := by
  refine ⟨by simp, ?_⟩
  linarith only [Real.log_two_gt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
