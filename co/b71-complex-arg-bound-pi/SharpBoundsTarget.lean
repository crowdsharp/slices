import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b71-complex-arg-bound-pi/ (exclude .lake/) -/


namespace SharpBounds

/-- Principal complex argument ceiling `|Complex.arg z| ≤ C` (`C = π`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ z : ℂ, |Complex.arg z| ≤ C

theorem target_bound : target_pred (3141593/1000000) := by
  refine ⟨by norm_num, fun z => (Complex.abs_arg_le_pi z).trans ?_⟩
  exact Real.pi_lt_d20.le.trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
