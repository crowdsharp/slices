import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Cheeger Sweep-Cut Cauchy–Schwarz Factor (∑_{(u,v)∈E} |g_u² − g_v²|)² ≤ C · d · (∑ g_u²) · E(g) (`cheeger-cauchy-sweep-factor`):
    Sharp factor C = 2 in the discrete co-area Cauchy–Schwarz inequality driving hard Cheeger. -/
def CheegerCauchySweepFactorBound (C : ℝ) : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (g : Fin n → ℝ),
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, 0 ≤ g u ∧ (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then |(g u) ^ 2 - (g v) ^ 2| else 0)) ^ 2) ≤
      C * (d : ℝ) * (∑ u : Fin n, (g u) ^ 2) *
        ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (g u - g v) ^ 2 else 0))

end SharpBounds

namespace SharpBounds

private theorem edgeSwap {n : ℕ} (A : Fin n → Fin n → Bool) (sym : ∀ u v,A u v=A v u)
    (F : Fin n → Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then F v u else 0) = ∑ u,∑ v,if A u v=true then F u v else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [sym j i]))

private theorem degSum {n d : ℕ} (A : Fin n → Fin n → Bool)
    (deg : ∀ u,(Finset.univ.filter (fun v => A u v=true)).card=d) (f : Fin n → ℝ) :
    (∑ u,∑ v,if A u v=true then f u else 0) = (d:ℝ)*∑ u,f u := by
  simp only [← Finset.sum_filter,Finset.sum_const,deg,nsmul_eq_mul,Finset.mul_sum]
theorem target_bound : CheegerCauchySweepFactorBound (2) := by
  classical
  intro n d A g sym hyp
  have deg := fun u => (hyp u).2
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2=true)
  have toE (F : Fin n → Fin n → ℝ) : (∑ u,∑ v,if A u v=true then F u v else 0) = ∑ p∈E,F p.1 p.2 := by
    simp [E,Finset.sum_filter,Fintype.sum_prod_type]
  let f (p : Fin n × Fin n) := |g p.1-g p.2|
  let h (p : Fin n × Fin n) := g p.1+g p.2
  have factor (u v : Fin n) : |g u^2-g v^2| = f (u,v)*h (u,v) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hyp u).1 (hyp v).1)]
    exact mul_comm _ _
  have minus (p : Fin n × Fin n) : f p^2 = (g p.1-g p.2)^2 := sq_abs _
  have plus : ∑ p∈E,h p^2 ≤ 4*(d:ℝ)*∑ u,g u^2 := by
    calc
      _ ≤ ∑ p∈E,2*(g p.1^2+g p.2^2) := Finset.sum_le_sum (fun p _ => by dsimp [h]; nlinarith [sq_nonneg (g p.1-g p.2)])
      _ = 2*((∑ p∈E,g p.1^2)+(∑ p∈E,g p.2^2)) := by rw [← Finset.mul_sum,Finset.sum_add_distrib]
      _ = _ := by
        rw [← toE (fun u _ => g u^2),← toE (fun _ v => g v^2),edgeSwap A sym (fun u _ => g u^2),degSum A deg (fun u => g u^2)]
        ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq E f h
  simp_rw [minus] at cs
  have non : 0 ≤ ∑ p∈E,(g p.1-g p.2)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have total := cs.trans (mul_le_mul_of_nonneg_left plus non)
  simp_rw [factor]
  rw [toE,toE]
  nlinarith only [total]
end SharpBounds

#print axioms SharpBounds.target_bound
