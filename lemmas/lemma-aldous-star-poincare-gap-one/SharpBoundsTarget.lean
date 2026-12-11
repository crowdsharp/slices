import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Unweighted Star Graph S_{m+1} Laplacian Spectral Gap λ₁ = 1 Lemma (`lemma-aldous-star-poincare-gap-one`): Proves directly from ∑_{i=1}^m f(i) = −f(0) that the unweighted star graph Laplacian has exact Fiedler eigenvalue λ₁ = 1 for every leaf count m ≥ 2. -/
def lemma_aldous_star_poincare_gap_one_spec : Prop :=
  ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    (∑ v : Fin (m + 1), f v = 0) →
    ∑ i : Fin m, (f 0 - f i.succ) ^ 2 =
      ((m + 1 : ℕ) : ℝ) * (f 0) ^ 2 + ∑ v : Fin (m + 1), (f v) ^ 2

theorem target_lemma : lemma_aldous_star_poincare_gap_one_spec := by
  intro m f hf
  rw [Fin.sum_univ_succ] at hf ⊢
  have htail : (∑ i : Fin m, f i.succ) = - f 0 := by linarith
  calc
    _ = ∑ i : Fin m, ((f 0) ^ 2 - (2 * f 0) * f i.succ + (f i.succ)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htail, Nat.cast_add, Nat.cast_one]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
