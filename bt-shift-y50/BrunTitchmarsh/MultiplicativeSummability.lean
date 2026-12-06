import BrunTitchmarsh.ConvolutionEulerFactors
import Mathlib.Analysis.PSeries

/-! A nonnegative converse to the Euler product theorem, proved without assuming
summability of the multiplicative function. Finite-prime sums and a summable
majorant bound every finite natural-number sum by a fixed exponential.
-/
namespace BrunTitchmarsh
open Finset

theorem sum_range_multiplicative_le_exp {f a g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n)
    (ha : ∀ p, p.Prime → 0 ≤ a p)
    (hloc : ∀ p, p.Prime → HasSum (fun k : ℕ => f (p ^ k)) (1 + a p))
    (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g)
    (hmajor : ∀ p, p.Prime → a p ≤ g p) (N : ℕ) :
    (∑ n ∈ range N, f n) ≤ Real.exp (∑' n, g n) := by
  classical
  have hlocnorm : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖f (p ^ k)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _)] using (hloc p hp).summable
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hlocnorm N).2
  let S := (range N).filter (fun n => n ≠ 0)
  have hS : ∀ n ∈ S, n ∈ N.smoothNumbers := by
    intro n hn
    obtain ⟨hnN, hn0⟩ := mem_filter.mp hn
    exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0) (mem_range.mp hnN)
  have heq : (∑ n ∈ range N, f n) =
      ∑ n ∈ S.subtype (fun n => n ∈ N.smoothNumbers), f n := by
    rw [sum_subtype_of_mem _ hS]
    symm
    apply sum_subset (filter_subset _ _)
    intro n _ hn
    have hn0 : n = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨by assumption, h⟩)
    simpa [hn0] using hf0
  calc
    _ = _ := heq
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p ^ k) :=
      sum_le_hasSum _ (fun n _ => hf n) hs
    _ = ∏ p ∈ N.primesBelow, (1 + a p) :=
      prod_congr rfl (fun p hp => (hloc p (Nat.mem_primesBelow.mp hp).2).tsum_eq)
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (g p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        linarith [ha p (Nat.mem_primesBelow.mp hp).2]
      · intro p hp
        have hm := hmajor p (Nat.mem_primesBelow.mp hp).2
        linarith [Real.add_one_le_exp (g p)]
    _ = Real.exp (∑ p ∈ N.primesBelow, g p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hg.sum_le_tsum _ (fun n _ => hg0 n))

/-- Local convergence and a summable majorant suffice for global summability. -/
theorem summable_multiplicative_of_local_majorant {f a g : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n)
    (ha : ∀ p, p.Prime → 0 ≤ a p)
    (hloc : ∀ p, p.Prime → HasSum (fun k : ℕ => f (p ^ k)) (1 + a p))
    (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g)
    (hmajor : ∀ p, p.Prime → a p ≤ g p) : Summable f :=
  summable_of_sum_range_le hf
    (sum_range_multiplicative_le_exp hf0 hf1 hf hmul ha hloc hg0 hg hmajor)

end BrunTitchmarsh
