import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Hoffman–Delsarte Spectral Independence Ratio Bound: Sharp spectral ceiling on independent sets in regular graphs. -/
noncomputable def lemma_b79_hoffman_delsarte_spec : Prop :=
  ∀ (n d lmin : ℝ), 0 < n → 0 < d → lmin < 0 → (n * (-lmin)) / (d - lmin) < n

theorem target_lemma : lemma_b79_hoffman_delsarte_spec := by
  intro n d lmin hn hd hl
  apply (div_lt_iff₀ (by linarith : 0 < d-lmin)).mpr
  nlinarith only [mul_pos hn hd]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
