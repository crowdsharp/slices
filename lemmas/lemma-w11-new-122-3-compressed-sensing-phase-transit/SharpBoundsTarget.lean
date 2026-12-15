import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-122-3-compressed-sensing-phase-transit`) feeding `summit-w11-compressed-sensing-phase-transition-donoho-tanner-frontier` (Donoho–Tanner ℓ₁ Sparse-Recovery Phase-Transition Constant Frontier):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (32, 18)) -/
def w11_new_122_3_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (32 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (18 : ℝ) * eR i) →
    (50 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (576 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_122_3_spec := by
  intro n u eL eR h
  have ht (i : Fin n) : (50 : ℝ) * (u i)^2 ≤ 576 * (eL i + eR i) := by
    linarith only [(h i).1, (h i).2]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  simpa only [Finset.mul_sum] using hs
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
