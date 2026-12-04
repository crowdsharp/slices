import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TwinJacobsthal.SixWheelReciprocalAsymptotic

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- A cubic local factor has no infinite prime-power tail. -/
theorem cubic_prime_power_hasSum (f : ℕ → ℝ) (p : ℕ) (h1 : f 1 = 1)
    (hz : ∀ k, f (p^(k+4)) = 0) :
    HasSum (fun k : ℕ => f (p^k)) (1+f p+f (p^2)+f (p^3)) := by
  have h : HasSum (fun k : ℕ => f (p^k)) (∑ k ∈ Finset.range 4, f (p^k)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hk4 : 4 ≤ k := by simpa using hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk4
    simpa [Nat.add_comm] using hz j
  simpa [Finset.sum_range_succ, h1] using h

theorem cubic_prime_power_norm_summable (f : ℕ → ℝ) (p : ℕ)
    (hz : ∀ k, f (p^(k+4)) = 0) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range 4)
  intro k hk
  have hk4 : 4 ≤ k := by simpa using hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk4
  simp [Nat.add_comm 4 j, hz j]

/-- Nonnegative local masses bounded by a summable sequence give a uniform product bound. -/
theorem finite_euler_mass_bound (a b : ℕ → ℝ) (s : Finset ℕ)
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n ∈ s, a n ≤ b n)
    (hb : ∀ n, 0 ≤ b n) (hs : Summable b) :
    ∏ n ∈ s, (1+a n) ≤ Real.exp (∑' n, b n) := by
  calc
    ∏ n ∈ s, (1+a n) ≤ ∏ n ∈ s, Real.exp (b n) := by
      apply Finset.prod_le_prod
      · intro n hn; exact add_nonneg zero_le_one (ha n)
      · intro n hn
        exact (add_le_add_left (hab n hn) 1).trans (by
          simpa [add_comm] using Real.add_one_le_exp (b n))
    _ = Real.exp (∑ n ∈ s, b n) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n, b n) := Real.exp_le_exp.mpr
      (hs.sum_le_tsum s (fun n _ => hb n))

/-- A converse convergence criterion for nonnegative multiplicative cubic kernels. -/
theorem cubic_multiplicative_summable (f b : ℕ → ℝ)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m*n) = f m*f n)
    (hz : ∀ p, p.Prime → ∀ k, f (p^(k+4)) = 0)
    (hb : ∀ n, 0 ≤ b n) (hs : Summable b)
    (hl : ∀ p, p.Prime → f p+f (p^2)+f (p^3) ≤ b p) : Summable f := by
  apply summable_of_sum_range_le hf (c := Real.exp (∑' n, b n))
  intro N
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 hmul (fun hp => cubic_prime_power_norm_summable f _ (hz _ hp)) N).2
  have hp : (∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p^k)) ≤
      Real.exp (∑' n, b n) := by
    have hloc : ∀ p ∈ N.primesBelow, (∑' k : ℕ, f (p^k)) =
        1+(f p+f (p^2)+f (p^3)) := by
      intro p hp
      rw [(cubic_prime_power_hasSum f p h1 (hz p (Nat.mem_primesBelow.mp hp).2)).tsum_eq]
      ring
    rw [Finset.prod_congr rfl hloc]
    apply finite_euler_mass_bound _ b _ (fun n => add_nonneg (add_nonneg (hf n) (hf (n^2))) (hf (n^3)))
      (fun p hp => hl p (Nat.mem_primesBelow.mp hp).2) hb hs
  have hi := (hasSum_subtype_iff_indicator).mp he
  have hsum := sum_le_hasSum (Finset.range N)
    (fun n _ => Set.indicator_nonneg (fun k _ => hf k) _) hi
  apply le_trans ?_ (hsum.trans hp)
  apply Finset.sum_le_sum
  intro n hn
  by_cases hn0 : n = 0
  · rw [hn0, h0]
    exact Set.indicator_nonneg (fun k _ => hf k) _
  · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
      (Nat.pos_of_ne_zero hn0) (Finset.mem_range.mp hn))]

end
end TwinJacobsthal
