import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Lower Discrete Cheeger Constant h(G) ≥ C · μ₂ (`cheeger-lower-laplacian-factor`):
    Exact lower Cheeger constant C = 1/2 relating edge expansion to Laplacian spectral gap. -/
def CheegerLowerLaplacianFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (μ₂ : ℝ),
    2 ≤ n → 0 ≤ μ₂ →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u = 0) →
      μ₂ * (∑ u : Fin n, (x u) ^ 2) ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (x u - x v) ^ 2 else 0)) →
    ∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      C * μ₂ * (S.card : ℝ) ≤ (((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem cut_bound : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (μ₂ : ℝ),
    2 ≤ n →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u = 0) →
      μ₂ * (∑ u : Fin n, (x u) ^ 2) ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (x u - x v) ^ 2 else 0)) →
    ∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      (μ₂ / 2) * (S.card : ℝ) ≤ (((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ) := by
  classical
  intro n A m hn sym ray S hs small
  let s : ℝ := S.card
  let z : ℝ := n
  have hz : 0<z := by dsimp [z]; positivity
  have hs2 : 2*s ≤ z := by dsimp [s,z]; exact_mod_cast small
  let T := Finset.univ \ S
  have sumF (a b : ℝ) : (∑ u : Fin n, if u∈S then a else b)=s*a+(z-s)*b := by
    have neg : (Finset.univ.filter (fun i : Fin n => i∉S)) = Finset.univ \ S := by ext; simp
    simp [Finset.sum_ite,neg,Finset.card_sdiff_of_subset (Finset.subset_univ S),s,z,
      Nat.cast_sub (show S.card ≤ n by simpa using Finset.card_le_univ S),add_comm]
  let x (u : Fin n) : ℝ := if u∈S then z-s else -s
  have centered : ∑ u,x u=0 := by rw [show (∑ u,x u)=_ from sumF (z-s) (-s)]; ring
  have variance : ∑ u,x u^2=z*s*(z-s) := by
    simp only [x,apply_ite (fun t : ℝ => t^2)]
    rw [sumF]; ring
  let B (u v : Fin n) := if u∈S ∧ v∉S ∧ A u v=true then (1:ℝ) else 0
  let E := (S ×ˢ T).filter (fun p => A p.1 p.2=true)
  have count : ∑ u,∑ v,B u v=(E.card:ℝ) := by
    rw [← Fintype.sum_prod_type']
    change (∑ p : Fin n × Fin n, if p.1∈S ∧ p.2∉S ∧ A p.1 p.2=true then (1:ℝ) else 0)=_
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,one_mul,mul_one,nsmul_eq_mul]
    apply congrArg (fun t : Finset (Fin n × Fin n) => (t.card:ℝ))
    ext p
    simp [E,T,and_assoc]
  have contribution (u v : Fin n) :
      (if A u v=true then (x u-x v)^2 else 0) = z^2 * (B u v+B v u) := by
    by_cases hu : u∈S <;> by_cases hv : v∈S <;> cases ha : A u v <;>
      simp [ha,← sym u v,x,B,hu,hv] <;> ring
  have energy : (∑ u,∑ v,if A u v=true then (x u-x v)^2 else 0)=z^2*((E.card:ℝ)+E.card) := by
    simp_rw [contribution,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [show (∑ u,∑ v,B v u)=(∑ u,∑ v,B u v) from Finset.sum_comm, count]
  have q := ray x centered
  rw [variance,energy] at q
  change m/2*s ≤ (E.card:ℝ)
  by_cases pos : 0≤m
  · have step : m*s*(z/2) ≤ m*s*(z-s) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg pos (Nat.cast_nonneg _))
    have b : z*(m/2*s) ≤ z*(E.card:ℝ) := by
      apply (mul_le_mul_iff_right₀ hz).mp
      nlinarith only [q,mul_le_mul_of_nonneg_left step hz.le]
    exact (mul_le_mul_iff_right₀ hz).mp b
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
theorem target_bound : CheegerLowerLaplacianFactorBound (1/2) := by
  intro n A m hn _ _ sym ray S hs small
  simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using cut_bound n A m hn sym ray S hs small
end SharpBounds

#print axioms SharpBounds.target_bound
