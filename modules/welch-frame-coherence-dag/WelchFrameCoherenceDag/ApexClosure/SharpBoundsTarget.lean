import WelchFrameCoherenceDag.Specs
import WelchFrameCoherenceDag.GramFrobeniusFrameOperatorIdentityAdapter
import WelchFrameCoherenceDag.FrameDiagonalCauchySchwarzLowerWitness
import WelchFrameCoherenceDag.OffDiagonalMaximumWelchExtractionWitness
import WelchFrameCoherenceDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d N : ℕ) (v : Fin N → Fin d → ℝ),
    1 ≤ d → d < N →
    (∀ i : Fin N, ∑ a : Fin d, (v i a) ^ 2 = 1) →
    ∃ (i j : Fin N), i ≠ j ∧
      (((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1))) ≤ (∑ a : Fin d, v i a * v j a) ^ 2

example : target_conjecture = WelchFrameCoherenceDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  WelchFrameCoherenceDag.ReductionGate.reduction_gate_ok
    WelchFrameCoherenceDag.GramFrobeniusFrameOperatorIdentityAdapter.gram_frame_frob_id_ok
    WelchFrameCoherenceDag.FrameDiagonalCauchySchwarzLowerWitness.frame_diag_cs_lower_ok
    WelchFrameCoherenceDag.OffDiagonalMaximumWelchExtractionWitness.off_diag_welch_max_ok

end SharpBounds
