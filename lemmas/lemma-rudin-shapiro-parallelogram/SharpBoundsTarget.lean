import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace CrowdSharp.Lemmas

/-- Rudin–Shapiro Recurrence Norm Identity: |P_{k+1}(z)|² + |Q_{k+1}(z)|² = 2(|P_k(z)|² + |Q_k(z)|²) -/
noncomputable def lemma_rudin_shapiro_parallelogram_spec : Prop :=
  ∀ P Q z : ℂ, ‖z‖ = 1 →
    ‖P + z * Q‖ ^ 2 + ‖P - z * Q‖ ^ 2 = 2 * (‖P‖ ^ 2 + ‖Q‖ ^ 2)

theorem target_lemma : lemma_rudin_shapiro_parallelogram_spec := by
  intro P Q z hz
  simpa [norm_mul,hz] using parallelogram_law_with_norm ℝ P (z*Q)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
