import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Signed Adjacency Spectral Bound (‖B x‖_∞ ≤ Δ(H) ‖x‖_∞ on ±1-Signed Graphs) (`lemma-signed-subgraph-row-sum-max-degree`): Proves via the maximum-modulus coordinate i* = argmax_i |x_i| that any eigenvalue λ of a ±1-signed adjacency matrix B supported on a graph H satisfies |λ| ≤ Δ(H). -/
def lemma_signed_subgraph_row_sum_max_degree_spec : Prop :=
  ∀ {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) (lam d : ℝ),
    (∃ i, x i ≠ 0) →
    (∀ i, ∑ j : Fin k, |B i j| ≤ d) →
    (∀ i, ∑ j : Fin k, B i j * x j = lam * x i) →
    |lam| ≤ d

theorem target_lemma : lemma_signed_subgraph_row_sum_max_degree_spec := by
  intro k hk B x lam d hx hrow he
  obtain ⟨j, hj⟩ := hx
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun t => |x t|) ⟨j,Finset.mem_univ j⟩
  have hi0 : 0 < |x i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ j))
  refine le_of_mul_le_mul_right ?_ hi0
  calc
    |lam| * |x i| = |∑ j, B i j * x j| := by rw [← abs_mul, he i]
    _ ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * |x i| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j hj) (abs_nonneg _)
    _ = (∑ j, |B i j|) * |x i| := (Finset.sum_mul ..).symm
    _ ≤ d * |x i| := mul_le_mul_of_nonneg_right (hrow i) hi0.le

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
