import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sinkhorn Diagonal Scaling Uniqueness Proof via Extremal Row/Column Weights (u_max · v_min ≤ 1 ≤ u_min · v_max) (`lemma-sinkhorn-uniqueness-extremal-index`): At j_max = argmax v_j, 1 = ∑_i u_i M_{i,j_max} v_{j_max} implies ∑_i M_{i,j_max} u_i = 1/v_{j_max}; meanwhile for every i, 1 = u_i ∑_j M_{ij} v_j ≤ u_i v_{j_max} (∑_j M_{ij}) = u_i v_{j_max}, so u_i ≥ 1/v_{j_max} for ALL i — forcing strict equality u_i = 1/v_{j_max} everywhere because M_{i,j_max} > 0! -/
def lemma_sinkhorn_uniqueness_extremal_index_spec : Prop :=
  ∀ (n : ℕ) (w u : Fin n → ℝ) (c : ℝ),
    1 ≤ n →
    (∀ i : Fin n, 0 < w i) → (∑ i : Fin n, w i = 1) →
    (∀ i : Fin n, c ≤ u i) → (∑ i : Fin n, w i * u i = c) →
    ∀ i : Fin n, u i = c

theorem target_lemma : lemma_sinkhorn_uniqueness_extremal_index_spec := by
  intro n w u c _ hw hsum hlo hu i
  have h : ∑ j, w j * (u j - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hu, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j).le (sub_nonneg.mpr (hlo j)))).mp h i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
