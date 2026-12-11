import Mathlib.Analysis.SpecialFunctions.Exp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-halasz-mean-value/ -/



namespace CrowdSharp.Lemmas

/-- Decay of the Halász envelope (1 + M) e^{-M} ≤ 1 for all M ≥ 0. -/
def halasz_envelope_le_one_spec : Prop :=
  ∀ M : ℝ, 0 ≤ M → (1 + M) * Real.exp (-M) ≤ 1

theorem target_lemma : halasz_envelope_le_one_spec := by
  intro M _
  calc
    (1 + M) * Real.exp (-M) ≤ Real.exp M * Real.exp (-M) :=
      mul_le_mul_of_nonneg_right (by simpa only [add_comm 1 M] using Real.add_one_le_exp M)
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
