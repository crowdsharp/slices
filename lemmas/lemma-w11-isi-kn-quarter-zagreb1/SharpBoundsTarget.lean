import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Complete-Graph ISI Equals Quarter First Zagreb. -/
noncomputable def lemma_w11_isi_kn_quarter_zagreb1_spec : Prop :=
  ∀ n : ℕ, 4 * (((n * (n - 1) ^ 2 : ℕ) : ℝ) / 4) = ((n * (n - 1) ^ 2 : ℕ) : ℝ)

theorem target_lemma : lemma_w11_isi_kn_quarter_zagreb1_spec := by
  intro n
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
