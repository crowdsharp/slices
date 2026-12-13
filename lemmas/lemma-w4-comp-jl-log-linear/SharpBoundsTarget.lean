import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- JL Dimension Scales Linearly in Bit-Length k: 200 ln(2^k) = 200 k ln 2. -/
noncomputable def lemma_w4_comp_jl_log_linear_spec : Prop :=
  ∀ k : ℕ, (200 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) = 200 * (k : ℝ) * Real.log 2

theorem target_lemma : lemma_w4_comp_jl_log_linear_spec := by
  unfold lemma_w4_comp_jl_log_linear_spec
  intro k
  push_cast
  rw [Real.log_pow]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
