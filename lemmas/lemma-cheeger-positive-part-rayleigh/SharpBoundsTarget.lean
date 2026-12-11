import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cheeger Positive-Part Laplacian Eigenvector Truncation Lemma (`lemma-cheeger-positive-part-rayleigh`): Crucial eigenvector-truncation step of Chung / Alon–Milman proving g = max(f, 0) preserves Rayleigh quotient ≤ μ₂ without factor-2 loss. -/
def lemma_cheeger_positive_part_rayleigh_spec : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin n → ℝ) (μ₂ : ℝ),
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ u : Fin n, (d : ℝ) * f u - (∑ v : Fin n, if adj u v = true then f v else 0) = μ₂ * f u) →
    let g : Fin n → ℝ := fun u => max (f u) 0
    ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (g u - g v) ^ 2 else 0)) ≤
      μ₂ * (∑ u : Fin n, (g u) ^ 2)


private theorem edgeSwap {n : ℕ} (A : Fin n → Fin n → Bool) (sym : ∀ u v,A u v=A v u)
    (F : Fin n → Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then F v u else 0) = ∑ u,∑ v,if A u v=true then F u v else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [sym j i]))

private theorem degSum {n d : ℕ} (A : Fin n → Fin n → Bool)
    (deg : ∀ u,(Finset.univ.filter (fun v => A u v=true)).card=d) (f : Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then f u else 0) = (d:ℝ)*∑ u,f u := by
  simp only [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,Finset.mul_sum]

theorem target_lemma : lemma_cheeger_positive_part_rayleigh_spec := by
  classical
  intro n d A f m sym deg eig
  let g (u : Fin n) := max (f u) 0
  change (1/2:ℝ)*(∑ u,∑ v,if A u v=true then (g u-g v)^2 else 0) ≤ m*∑ u,g u^2
  have edge (u v : Fin n) : (g u-g v)^2 ≤ (f u-f v)*(g u-g v) := by
    dsimp [g]
    rcases le_total (f u) 0 with hu|hu <;> rcases le_total (f v) 0 with hv|hv <;>
      simp [max_eq_left,max_eq_right, *] <;> first | nlinarith | nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hv] | nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hv]
  let t (u v : Fin n) := (f u-f v)*g u
  have calcE : (∑ u,∑ v,if A u v=true then (g u-g v)^2 else 0) ≤
      (∑ u,∑ v,if A u v=true then t u v else 0)+(∑ u,∑ v,if A u v=true then t v u else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    cases h : A u v <;> simp [t] <;> nlinarith [edge u v]
  have one (u : Fin n) : (∑ v,if A u v=true then t u v else 0) = m*g u^2 := by
    have conv (v : Fin n) : (if A u v=true then t u v else 0) =
        ((if A u v=true then f u else 0)-(if A u v=true then f v else 0))*g u := by cases h : A u v <;> simp [t]
    simp_rw [conv]
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
    rw [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,eig]
    dsimp [g]
    rcases le_total (f u) 0 with hu|hu <;> simp [max_eq_left,max_eq_right, *] <;> ring
  rw [edgeSwap A sym t] at calcE
  simp_rw [one] at calcE
  rw [← Finset.mul_sum] at calcE
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
