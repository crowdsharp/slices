import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b62-sinc-peak-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon–Nyquist sinc kernel bound: `|sin x / x| ≤ C` for all `x ≠ 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, x ≠ 0 → |Real.sin x / x| ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro x hx
  rw [abs_div, div_le_one (abs_pos.mpr hx)]
  exact Real.abs_sin_le_abs

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
