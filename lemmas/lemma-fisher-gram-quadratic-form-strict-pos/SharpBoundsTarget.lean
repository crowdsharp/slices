import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_fisher_gram_quadratic_form_strict_pos_spec : Prop :=
  ∀ (v : ℕ) (r : Fin v → ℝ) (lam : ℝ) (x : Fin v → ℝ),
    0 ≤ lam → (∀ i : Fin v, lam < r i) → (∃ i : Fin v, x i ≠ 0) →
    0 < (∑ i : Fin v, (r i - lam) * ((x i) ^ 2)) + lam * ((∑ i : Fin v, x i) ^ 2)
private theorem gram_pos (v : ℕ) (r : Fin v → ℝ) (lam : ℝ) (x : Fin v → ℝ)
    (hl : 0 ≤ lam) (hr : ∀ i, lam < r i) (hx : ∃ i, x i ≠ 0) :
    0 < (∑ i, (r i-lam)*(x i)^2) + lam*(∑ i,x i)^2 := by
  obtain ⟨i, hi⟩ := hx
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg hl (sq_nonneg _))
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sub_nonneg.2 (hr j).le) (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (sub_pos.2 (hr i)) (sq_pos_of_ne_zero hi)⟩
theorem target_lemma : lemma_fisher_gram_quadratic_form_strict_pos_spec := gram_pos
#print axioms target_lemma
end CrowdSharp.Lemmas
