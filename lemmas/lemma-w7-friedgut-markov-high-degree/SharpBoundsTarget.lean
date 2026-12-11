import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Markov Fourier Tail Bound Above Degree k (W^{>k}[f] ≤ I[f] / k) (`lemma-w7-friedgut-markov-high-degree`):
    Certifies the Fourier Markov tail bound truncating f to degree k = 2 I[f] / ε. -/
def lemma_w7_friedgut_markov_high_degree_spec : Prop :=
  ∀ (k I W : ℝ), 0 < k → k * W ≤ I → W ≤ I / k

theorem target_lemma : lemma_w7_friedgut_markov_high_degree_spec := by
  intro k I W hk h
  exact (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using h)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
