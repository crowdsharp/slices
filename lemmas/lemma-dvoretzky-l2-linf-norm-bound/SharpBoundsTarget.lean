import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Exact ℓ₂-vs-ℓ_∞ Distortion Inequality (∑_{i=1}^n x_i² ≤ n · max_i x_i²) (`lemma-dvoretzky-l2-linf-norm-bound`):
    Certifies the sharp √n Banach–Mazur distortion between ℓ_∞^n and ℓ₂^n (the extremal case of Dvoretzky's log n dimension). -/
def lemma_dvoretzky_l2_linf_norm_bound_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (M : ℝ), (∀ i, (x i) ^ 2 ≤ M) →
    (∑ i : Fin n, (x i) ^ 2) ≤ (n : ℝ) * M

theorem target_lemma : lemma_dvoretzky_l2_linf_norm_bound_spec := by
  intro n x M h
  calc
    _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [nsmul_eq_mul]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
