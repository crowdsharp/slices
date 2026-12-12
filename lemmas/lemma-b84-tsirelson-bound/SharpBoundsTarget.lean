import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Tsirelson Quantum CHSH Operator Norm Bound: Bounds all quantum bipartite correlations strictly below no-signaling 4. -/
noncomputable def lemma_b84_tsirelson_bound_spec : Prop :=
  ∀ (d : ℕ) (a₀ a₁ b₀ b₁ : Fin d → ℝ), (∑ i, (a₀ i) ^ 2) = 1 → (∑ i, (a₁ i) ^ 2) = 1 → (∑ i, (b₀ i) ^ 2) = 1 → (∑ i, (b₁ i) ^ 2) = 1 → |(∑ i, a₀ i * (b₀ i + b₁ i)) + (∑ i, a₁ i * (b₀ i - b₁ i))| ≤ 2 * Real.sqrt 2


end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
private theorem pairedNorm {d : ℕ} (v0 v1 : Fin d → ℝ)
    (h0 : (∑ k, (v0 k)^2) = 1) (h1 : (∑ k, (v1 k)^2) = 1) :
    (∑ k, (v0 k+v1 k)^2) + (∑ k, (v0 k-v1 k)^2) = 4 := by

  calc
    _ = ∑ k : Fin d, ((v0 k + v1 k)^2 + (v0 k - v1 k)^2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ k : Fin d, (2*(v0 k)^2 + 2*(v1 k)^2) := by
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h0,h1]; norm_num

theorem target_lemma : lemma_b84_tsirelson_bound_spec := by
  intro d u0 u1 v0 v1 hu0 hu1 hv0 hv1
  let U (i : Fin d × Fin 2) := if i.2 = 0 then u0 i.1 else u1 i.1
  let V (i : Fin d × Fin 2) := if i.2 = 0 then v0 i.1+v1 i.1 else v0 i.1-v1 i.1
  have hV := pairedNorm v0 v1 hv0 hv1
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin 2)) U V
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,U,V,Finset.sum_add_distrib,
       Finset.sum_sub_distrib,mul_add,mul_sub,hu0,hu1] at h
  rw [← mul_add,hV] at h
  norm_num at h
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]

  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (2:ℝ)^2*2=8 by norm_num]
  simpa only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
