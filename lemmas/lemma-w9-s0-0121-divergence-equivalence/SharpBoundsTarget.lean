import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0121-divergence-equivalence`) feeding `summit-divergence-equivalence` (Information-Theoretic Divergence Equivalence (Pinsker, Chi-Square & Hellinger)):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 11/5) -/
def w9_s0_0121_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((11 : ℝ) / (5 : ℝ))) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas


private theorem weightedSquares (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ) (hw : (∑ i, w i) = 1) :
    (∑ i, w i * (x i - θ)^2) =
      (∑ i, w i * (x i - (∑ j, w j * x j))^2) + ((∑ j, w j*x j)-θ)^2 := by
  let μ : ℝ := ∑ j, w j * x j
  change (∑ i, w i*(x i-θ)^2) = (∑ i, w i*(x i-μ)^2) + (μ-θ)^2
  calc
    _ = ∑ i, (w i*(x i-μ)^2 + (2*(μ-θ))*(w i*x i) + w i*(θ^2-μ^2)) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw]
      change (∑ i, w i*(x i-μ)^2) + (2*(μ-θ))*μ + 1*(θ^2-μ^2) = _
      ring

theorem target_lemma : w9_s0_0121_spec := by
  intro n w x _ hw
  rw [weightedSquares n w x (11 / 5 : ℝ) hw]
  exact le_add_of_nonneg_right (sq_nonneg _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
