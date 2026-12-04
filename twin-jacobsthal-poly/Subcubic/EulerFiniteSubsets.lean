import Subcubic.EulerFiniteCertificates

/-! The certified finite product bounds every subset of the small odd primes. -/
namespace Subcubic
open scoped BigOperators

theorem nonnegative_prod_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => by linarith [hf i (hst hi)])
  have hrest : 1 ≤ ∏ i ∈ t \ s, f i :=
    by
      have h := Finset.prod_le_prod (fun _ (_ : _ ∈ t \ s) => (by norm_num : (0:ℝ) ≤ 1))
        (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
      simpa using h
  rw [← Finset.prod_sdiff hst]
  nlinarith

theorem euler_small_subset_le_block (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≤ 3722) :
    (∏ p ∈ s, (1+f p)) ≤ eulerFiniteBlock f 0 1860 := by
  rw [eulerFiniteBlock_eq_prod]
  have hmap : s.image (fun p => p/2) ⊆ Finset.Icc 1 1860 := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have ht := hs p hp
    have hp2 := ht.1.two_le
    have ho := odd_eq_two_half_add_one ht.2.1
    exact Finset.mem_Icc.mpr (by omega)
  calc
    (∏ p ∈ s, (1+f p)) =
        ∏ k ∈ s.image (fun p => p/2), eulerOddPrimeFactor f k := by
      rw [Finset.prod_image (odd_half_injOn (fun p hp => (hs p hp).2.1))]
      apply Finset.prod_congr rfl
      intro p hp
      have hh := hs p hp
      rw [eulerOddPrimeFactor, ← odd_eq_two_half_add_one hh.2.1, if_pos hh.1]
    _ ≤ _ := nonnegative_prod_subset hmap (by
      intro k hk
      unfold eulerOddPrimeFactor
      split_ifs <;> linarith [hf (2*k+1)])

theorem euler_prime_product_split (f : ℕ → ℝ) (s : Finset ℕ) :
    (∏ p ∈ s, (1+f p)) =
      (∏ p ∈ s.filter (fun p => p ≤ 3722), (1+f p)) *
        (∏ p ∈ s.filter (fun p => 3722 < p), (1+f p)) := by
  simpa only [not_le] using (Finset.prod_filter_mul_prod_filter_not s
    (fun p => p ≤ 3722) (fun p => 1+f p)).symm

end Subcubic
