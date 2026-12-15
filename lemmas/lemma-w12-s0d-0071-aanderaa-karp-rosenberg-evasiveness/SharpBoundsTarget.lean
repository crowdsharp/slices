import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0071-aanderaa-karp-rosenberg-evasiveness`) feeding `summit-aanderaa-karp-rosenberg-evasiveness` (Aanderaa–Karp–Rosenberg Monotone Graph-Property Evasiveness Conjecture (D(P) = C(n, 2))):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (31/34, 3/34)) -/
def w12_s0d_0071_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((31 : ℝ) / (34 : ℝ)) * (u i) ^ 2 + ((3 : ℝ) / (34 : ℝ)) * (v i) ^ 2 -
      (((31 : ℝ) / (34 : ℝ)) * u i + ((3 : ℝ) / (34 : ℝ)) * v i) ^ 2)) =
      ((93 : ℝ) / (1156 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0071_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms target_lemma
end CrowdSharp.Lemmas
