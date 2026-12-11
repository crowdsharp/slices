import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Popoviciu Bounded-Interval Variance Inequality (a ≤ X ≤ b ⟹ Var(X) ≤ (b − a)² / 4) (`lemma-popoviciu-bounded-interval-variance`): Since (x_k − a)(b − x_k) ≥ 0 implies (x_k − (a+b)/2)² ≤ (b−a)²/4 and the mean μ minimizes squared error, discrete variance never exceeds (b−a)²/4. -/
def lemma_popoviciu_bounded_interval_variance_spec : Prop :=
  ∀ (m : ℕ) (a b : ℝ) (x : Fin m → ℝ),
    1 ≤ m → a ≤ b →
    (∀ k : Fin m, a ≤ x k ∧ x k ≤ b) →
    (((1 : ℝ) / (m : ℝ)) * ∑ k : Fin m, (x k - ((1 : ℝ) / (m : ℝ)) * ∑ j : Fin m, x j) ^ 2) ≤
      ((b - a) ^ 2) / 4

private theorem interval_var {m : ℕ} (a b : ℝ) (x : Fin m → ℝ) (hm : 0 < m)
    (hx : ∀ k,a≤x k ∧ x k≤b) :
    (1/(m:ℝ)) * (∑ k,(x k - (1/(m:ℝ)) * ∑ j,x j)^2) ≤ (b-a)^2/4 := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  let μ := (1/(m:ℝ)) * ∑ k,x k
  have hxμ : ∑ k,x k = m * μ := by dsimp [μ]; field_simp
  have hsq (i) : (x i-μ)^2 ≤ (b-a)^2/4 - (μ-(a+b)/2)^2 + (a+b-2*μ)*(x i-μ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hx i).2)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsq i)
  have hsum : (∑ i,(x i-μ)) = 0 := by rw [Finset.sum_sub_distrib]; simp [hxμ]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hsum,mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change 1/(m:ℝ)*(∑ i,(x i-μ)^2) ≤ _
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ hm').2
  nlinarith only [hh,mul_nonneg hm'.le (sq_nonneg (μ-(a+b)/2))]

theorem target_lemma : lemma_popoviciu_bounded_interval_variance_spec := by
  intro m a b x hm hb hx
  exact interval_var a b x hm hx

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
