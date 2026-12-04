import TwinJacobsthal.Pass107Arithmetic

namespace TwinJacobsthal.Pass132
open Pass107
noncomputable section
set_option maxHeartbeats 2500000

theorem expectation_exp_product {P : Finset ℕ} (hp : ∀ p ∈ P, 3 ≤ p)
    (t : ℕ → ℝ) (a : ℝ) :
    expectation P t (fun u => Real.exp (a*u)) =
      ∏ p ∈ P, (1 + (2/(p:ℝ))*(Real.exp (a*t p)-1)) := by
  induction P using Finset.induction_on with
  | empty => simp [expectation,atom,Goldbach.LogDP.sieveDensity]
  | @insert p P hnot ih =>
    have hp3 := hp p (Finset.mem_insert_self _ _)
    have hP : ∀ r ∈ P, 3 ≤ r := fun r hr => hp r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hnot, ← ih hP]
    conv_lhs => unfold expectation
    rw [Finset.sum_powerset_insert hnot]
    have h₁ : (∑ D ∈ P.powerset, atom (insert p P) D * Real.exp (a * ∑ r ∈ D,t r)) =
        (1-2/(p:ℝ))*expectation P t (fun u => Real.exp (a*u)) := by
      unfold expectation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      rw [atom_absent hnot]
      ring
    have h₂ : (∑ D ∈ P.powerset, atom (insert p P) (insert p D) *
        Real.exp (a * ∑ r ∈ insert p D,t r)) =
        ((2/(p:ℝ))*Real.exp (a*t p))*expectation P t (fun u => Real.exp (a*u)) := by
      unfold expectation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      have hnD : p ∉ D := fun hm => hnot (Finset.mem_powerset.mp hD hm)
      rw [atom_present hnot hD hp3,Finset.sum_insert hnD,mul_add,Real.exp_add]
      ring
    simp only [Function.comp_apply,h₁,h₂]
    ring

/-- A Chernoff bound for the actual finite distribution of prime products. -/
theorem exponential_tail {P : Finset ℕ} (hp : ∀ p ∈ P, 3 ≤ p)
    (t : ℕ → ℝ) (ht : ∀ p ∈ P, 0 ≤ t p) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    1-cdf P t x ≤ Real.exp ((∑ p ∈ P, (2/(p:ℝ))*(Real.exp (a*t p)-1))-a*x) := by
  have hm : Real.exp (a*x)*(1-cdf P t x) ≤ expectation P t (fun u => Real.exp (a*u)) := by
    have h := expect_mono hp t (F:=fun u => Real.exp (a*x)*(1-cut x u))
      (G:=fun u => Real.exp (a*u)) (fun u => by
        by_cases hu : u ≤ x
        · simp [cut,hu,Real.exp_nonneg]
        · simp only [cut,if_neg hu,sub_zero,mul_one,Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hu) ha)
    convert h using 1
    unfold cdf expectation
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,atom_total hp,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D hD
    ring
  have hprod : expectation P t (fun u => Real.exp (a*u)) ≤
      Real.exp (∑ p ∈ P, (2/(p:ℝ))*(Real.exp (a*t p)-1)) := by
    rw [expectation_exp_product hp, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp'
      have he := Real.one_le_exp (mul_nonneg ha (ht p hp'))
      exact add_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr he))
    · intro p hp'
      linarith only [Real.add_one_le_exp ((2/(p:ℝ))*(Real.exp (a*t p)-1))]
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos (a*x))).mpr (by simpa only [mul_comm] using hm.trans hprod)

end
end TwinJacobsthal.Pass132
