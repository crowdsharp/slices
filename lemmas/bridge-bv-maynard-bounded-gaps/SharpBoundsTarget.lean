import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Threshold bridge: under level θ > 0, M_k > 2/θ guarantees strictly positive net prime-pair weight. -/
def bridge_bv_maynard_spec : Prop :=
  ∀ (θ M : ℝ), 0 < θ → 2 / θ < M →
    0 < θ * M - 2

theorem target_lemma : bridge_bv_maynard_spec := by
  intro θ M hθ h
  have he := (div_lt_iff₀ hθ).mp h
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
