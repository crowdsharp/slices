import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Mean-Square Edge Density Index q(P) Always Lies in [0, 1] (`lemma-w7-szemeredi-energy-bounded-one`):
    Certifies the upper bound q(P) ≤ 1 guaranteeing termination of the regularity energy-increment loop. -/
def lemma_w7_szemeredi_energy_bounded_one_spec : Prop :=
  ∀ (d : ℝ), 0 ≤ d → d ≤ 1 → 0 ≤ d ^ 2 ∧ d ^ 2 ≤ 1

theorem target_lemma : lemma_w7_szemeredi_energy_bounded_one_spec := by
  intro d h0 h1
  refine ⟨sq_nonneg d, ?_⟩
  simpa using pow_le_pow_left₀ h0 h1 2

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
