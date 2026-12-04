import TwinJacobsthal.Pass126FiniteAbel

namespace TwinJacobsthal.Pass126
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def prefixMax (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | n + 1 => max (prefixMax w n) (w (n + 1))

theorem prefixMax_dominates (w : ℕ → ℝ) (n : ℕ) : w n ≤ prefixMax w n := by
  cases n
  · exact le_rfl
  · exact le_max_right _ _

theorem prefixMax_mono (w : ℕ → ℝ) : Monotone (prefixMax w) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem prefixMax_nonneg (w : ℕ → ℝ) (h : 0 ≤ w 0) (n : ℕ) : 0 ≤ prefixMax w n :=
  h.trans (prefixMax_mono w (Nat.zero_le n))

theorem prefixMax_variation (w : ℕ → ℝ) (h : 0 ≤ w 0) (n : ℕ) :
    variationCost (prefixMax w) n = 2 * prefixMax w n :=
  variationCost_of_monotone _ _ (fun k _ => prefixMax_nonneg w h k)
    (fun k _ => prefixMax_mono w (Nat.le_succ k))

theorem weighted_prefixMax_le (w A : ℕ → ℝ) (n : ℕ)
    (hA : ∀ k ≤ n, 0 ≤ A (k + 1) - A k) :
    (∑ k ∈ Finset.range (n + 1), w k * (A (k + 1) - A k)) ≤
      ∑ k ∈ Finset.range (n + 1), prefixMax w k * (A (k + 1) - A k) := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (prefixMax_dominates w k)
    (hA k (by have := Finset.mem_range.mp hk; omega))

theorem prefixMax_abel_upper (w A B : ℕ → ℝ) (n : ℕ) (c eps : ℝ)
    (hw : 0 ≤ w 0) (hA : ∀ k ≤ n, 0 ≤ A (k + 1) - A k)
    (he : ∀ k ≤ n + 1, |A k - B k - c| ≤ eps) :
    (∑ k ∈ Finset.range (n + 1), w k * (A (k + 1) - A k)) ≤
      (∑ k ∈ Finset.range (n + 1), prefixMax w k * (B (k + 1) - B k)) +
        2 * eps * prefixMax w n := by
  have hh := cumulative_weighted_upper (prefixMax w) A B n c eps he
  rw [prefixMax_variation w hw n] at hh
  have ht := (weighted_prefixMax_le w A n hA).trans hh
  nlinarith only [ht]

/-- The minimum of the raw-variation and prefix-maximum bounds is certified,
not merely a numerical heuristic for choosing a smaller error. -/
theorem two_abel_majorants (w A B : ℕ → ℝ) (n : ℕ) (c eps : ℝ)
    (hw : 0 ≤ w 0) (hA : ∀ k ≤ n, 0 ≤ A (k + 1) - A k)
    (he : ∀ k ≤ n + 1, |A k - B k - c| ≤ eps) :
    (∑ k ∈ Finset.range (n + 1), w k * (A (k + 1) - A k)) ≤
      min ((∑ k ∈ Finset.range (n + 1), w k * (B (k + 1) - B k)) + eps * variationCost w n)
        ((∑ k ∈ Finset.range (n + 1), prefixMax w k * (B (k + 1) - B k)) +
          2 * eps * prefixMax w n) :=
  le_min (cumulative_weighted_upper w A B n c eps he)
    (prefixMax_abel_upper w A B n c eps hw hA he)

end
end TwinJacobsthal.Pass126
