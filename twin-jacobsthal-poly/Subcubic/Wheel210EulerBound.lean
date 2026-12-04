import Subcubic.Wheel210EulerFiniteBound

/-! Uniform numerical Euler-product bound over any finite set of primes > 7. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem wheelEuler_product_upper (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p) :
    (∏ p ∈ s, (1+wheelEulerTerm p)) < (10333/10000 : ℝ) := by
  have ho : ∀ p ∈ s, Odd p := by
    intro p hp
    exact Nat.odd_iff.mpr ((hs p hp).1.eq_two_or_odd.resolve_left (by have := (hs p hp).2; omega))
  have hsmall := (euler_small_subset_le_block wheelEulerTerm wheelEulerTerm_nonneg
    (s.filter (fun p => p ≤ 3722)) (by
      intro p hp
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact ⟨(hs p hp).1, ho p hp, hle⟩)).trans wheelEuler_small_product_upper
  have htail := wheelEuler_tail_product (s.filter (fun p => 3722 < p)) (by
    intro p hp
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
    exact ⟨ho p hp, hlt⟩)
  rw [euler_prime_product_split]
  have h := mul_le_mul hsmall htail.le
    (Finset.prod_nonneg (fun p _ => by linarith [wheelEulerTerm_nonneg p]))
    (by norm_num : (0 : ℝ) ≤ 10331108718/10000000000)
  exact h.trans_lt (by norm_num)

end Subcubic.Wheel210
