import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_cayley_normsq_id_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_cayley_normsq_id_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-cayley-normsq-id`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-cayley-normsq-id/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Cayley Transform Modulus-Squared Identity: ‖z + i‖² - ‖z - i‖² = 4 Im(z) -/
noncomputable def lem_b71_cayley_normsq_id_spec : Prop :=
  ∀ z : ℂ, ‖z + Complex.I‖ ^ 2 - ‖z - Complex.I‖ ^ 2 = 4 * z.im

theorem target_lemma : lem_b71_cayley_normsq_id_spec := by
  intro z
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
