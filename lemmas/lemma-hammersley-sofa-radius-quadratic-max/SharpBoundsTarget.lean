import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_hammersley_sofa_radius_quadratic_max/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hammersley Telephone Sofa Exact Optimal Inner-Semicircle Radius (r* = 2 / π) (`lemma-hammersley-sofa-radius-quadratic-max`): Completing the square on Hammersley's telephone area A(r) = 2(π/4) + 1·(2r) − π r²/2 proves unique maximization at r = 2/π with exact value π/2 + 2/π. -/
def lemma_hammersley_sofa_radius_quadratic_max_spec : Prop :=
  ∀ r : ℝ,
    (Real.pi / 2) + 2 * r - (Real.pi / 2) * (r ^ 2) =
      ((Real.pi / 2) + (2 / Real.pi)) - (Real.pi / 2) * ((r - (2 / Real.pi)) ^ 2)

theorem target_lemma : lemma_hammersley_sofa_radius_quadratic_max_spec := by
  intro r
  field_simp [Real.pi_pos.ne']
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
