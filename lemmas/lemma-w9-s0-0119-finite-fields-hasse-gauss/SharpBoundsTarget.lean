import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0119-finite-fields-hasse-gauss`) feeding `summit-finite-fields-hasse-gauss` (Fermat, Wilson, Chevalley–Warning, Hasse–Weil & Gauss Sums):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (9, 5)) -/
def w9_s0_0119_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((9 : ℝ) * u i + (5 : ℝ) * v i) ^ 2 + ((9 : ℝ) * u i - (5 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((81 : ℝ) * (u i) ^ 2 + (25 : ℝ) * (v i) ^ 2))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0119_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
