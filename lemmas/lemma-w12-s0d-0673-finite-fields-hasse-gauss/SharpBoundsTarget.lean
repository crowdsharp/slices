import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0673-finite-fields-hasse-gauss`) feeding `summit-finite-fields-hasse-gauss` (Fermat, Wilson, Chevalley–Warning, Hasse–Weil & Gauss Sums):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (18, 18)) -/
def w12_s0d_0673_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((18 : ℝ) * u i + (18 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((18 : ℝ) * u i - (18 : ℝ) * v i) ^ 2) =
      (648 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (648 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0673_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
