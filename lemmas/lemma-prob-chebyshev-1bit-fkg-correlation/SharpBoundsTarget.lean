import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Bit Chebyshev–Harris–FKG Monotone Covariance Identity: (f(1) − f(0))(g(1) − g(0)) ≥ 0 ⟹ E[fg] ≥ E[f] E[g]
CrowdSharp Structural Lemma `lemma-prob-chebyshev-1bit-fkg-correlation` (Probabilistic Combinatorics & Percolation — `summit-martingale-correlation`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-chebyshev-1bit-fkg-correlation`. -/
def prob_chebyshev_1bit_fkg_correlation : Prop :=
  ∀ f0 f1 g0 g1 : ℝ, f0 ≤ f1 → g0 ≤ g1 →
    ((f0 + f1) / 2) * ((g0 + g1) / 2) ≤ (f0 * g0 + f1 * g1) / 2

theorem target_lemma : prob_chebyshev_1bit_fkg_correlation := by
  intro f0 f1 g0 g1 hf hg
  have h := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)
  linarith only [h]

#print axioms target_lemma
end CrowdSharp.Lemmas
