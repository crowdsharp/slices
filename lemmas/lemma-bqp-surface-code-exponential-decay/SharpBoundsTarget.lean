import Mathlib.Data.Real.Basic

/-!
# Sub-Threshold Surface Code Exponential Logical Error Suppression
CrowdSharp Structural Lemma `lemma-bqp-surface-code-exponential-decay` (BQP & Quantum Complexity — `summit-qma-qpcp-qip-fault-tolerance`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-surface-code-exponential-decay`. -/
def bqp_surface_code_exponential_decay : Prop :=
  ∀ (p pth : ℝ) (d : ℕ), 0 < p → p < pth → d ≥ 1 →
    0 < (p / pth) ^ d ∧ (p / pth) ^ d < 1

theorem target_lemma : bqp_surface_code_exponential_decay := by
  intro p pth d hp hlt hd
  have hpth : 0 < pth := hp.trans hlt
  have hpos := div_pos hp hpth
  have hunit : p / pth < 1 := (div_lt_one hpth).2 hlt
  exact ⟨pow_pos hpos d, pow_lt_one₀ hpos.le hunit (by omega)⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
