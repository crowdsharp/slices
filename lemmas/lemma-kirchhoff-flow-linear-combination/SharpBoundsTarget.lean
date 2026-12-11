import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kirchhoff Vertex-Conservation Linear Combination Closure (`lemma-kirchhoff-flow-linear-combination`): Integer linear combinations α f₁ + β f₂ of conserved edge flows preserve Kirchhoff net-zero divergence at every vertex. -/
def lemma_kirchhoff_flow_linear_combination_spec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n) (f₁ f₂ : Fin m → ℤ) (α β : ℤ),
    (∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f₁ e) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f₁ e)) →
    (∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f₂ e) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f₂ e)) →
    ∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), (α * f₁ e + β * f₂ e)) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), (α * f₁ e + β * f₂ e))

theorem target_lemma : lemma_kirchhoff_flow_linear_combination_spec := by
  intro n m u v f g a b hf hg x
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hf x,hg x]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
