import Subcubic.RankinEulerProduct
import Subcubic.MertensRankinPrimeTail

/-! Preserve the Rankin conclusions using only partial Mertens. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem mertens_rankin_prime_sum_bound (hmertens : PartialMertensInput 100000 (7/25000))
    {z : ℝ} (hz : 100000 ≤ z) :
    (∑ p ∈ primeWindow 3 z, (p : ℝ)^(-(4/5 : ℝ))) ≤ rankinPrimeEnvelope z := by
  classical
  have hs : primeWindow 3 z = primeWindow 3 100000 ∪ primeWindow 100000 z := by
    ext p
    simp only [Finset.mem_union, mem_primeWindow]
    constructor
    · rintro ⟨hp, ha, hc⟩
      rcases lt_or_ge (p : ℝ) 100000 with hb | hb
      · exact Or.inl ⟨hp, ha, hb⟩
      · exact Or.inr ⟨hp, hb, hc⟩
    · rintro (⟨hp, ha, hb⟩ | ⟨hp, hb, hc⟩)
      · exact ⟨hp, ha, hb.trans_le hz⟩
      · exact ⟨hp, by linarith, hc⟩
  have hd : Disjoint (primeWindow 3 100000) (primeWindow 100000 z) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_primeWindow.mp hq).2.1) (mem_primeWindow.mp hp).2.2
  rw [hs, Finset.sum_union hd]
  exact (add_le_add_left (mertens_rankin_prime_tail_bound_log hmertens hz) _).trans_eq
    (by dsimp only [rankinPrimeEnvelope, rankinPrimePrefix]; ring)

theorem mertens_rankin_euler_product_bound (hmertens : PartialMertensInput 100000 (7/25000))
    {z : ℝ} (hz : 100000 ≤ z) :
    (∏ p ∈ primeWindow 3 z, (1+(p : ℝ)^(-(4/5 : ℝ)))) ≤
      Real.exp (rankinPrimeEnvelope z) := by
  have hprod : (∏ p ∈ primeWindow 3 z, (1+(p : ℝ)^(-(4/5 : ℝ)))) ≤
      Real.exp (∑ p ∈ primeWindow 3 z, (p : ℝ)^(-(4/5 : ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      exact add_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    · intro p hp
      simpa only [add_comm] using Real.add_one_le_exp ((p : ℝ)^(-(4/5 : ℝ)))
  exact hprod.trans (Real.exp_le_exp.mpr (mertens_rankin_prime_sum_bound hmertens hz))


end Subcubic
