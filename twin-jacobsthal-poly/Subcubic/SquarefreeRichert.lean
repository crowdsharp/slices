import Subcubic.FullSquareDeletion

/-! Sharp finite Richert counting after full prime-square deletion.
A surviving positive weight is at most lambda, yielding a lambda (rather than
k) coefficient on the count of odd squarefree almost-primes. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

noncomputable def oddSquarefreeAlmostPrimeSet (A : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact A.filter (OddSquarefreeAlmostPrime k)

theorem oddSquarefreeAlmostPrimeSet_oddPart (A : Finset ℕ) (k : ℕ) :
    oddSquarefreeAlmostPrimeSet (A.filter Odd) k = oddSquarefreeAlmostPrimeSet A k := by
  classical
  ext a
  simp only [oddSquarefreeAlmostPrimeSet,Finset.mem_filter,OddSquarefreeAlmostPrime]
  tauto

theorem odd_squarefree_count_pos_implies_witness {A : Finset ℕ} {k : ℕ}
    (h : (0:ℝ) < (oddSquarefreeAlmostPrimeSet A k).card) :
    ∃ a ∈ A, OddSquarefreeAlmostPrime k a := by
  classical
  have hn : 0 < (oddSquarefreeAlmostPrimeSet A k).card := by exact_mod_cast h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hn
  exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩

theorem full_square_richert_lower {A : Finset ℕ} {k : ℕ} {k₂ z y U : ℝ}
    (hy : 1<y) (hlam : 0≤(k:ℝ)+1-k₂) :
    ((k:ℝ)+1-k₂)*(siftedSet A z).card -
      (∑ p ∈ primeWindow z y, logWeight y p*(siftedSet (divisibleSet A p) z).card) -
      ((k:ℝ)+1-k₂)*(∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ)) ≤
      ∑ a ∈ cleanSiftedSet A z U, richertWeight k k₂ z y a := by
  classical
  have hraw := square_deletion_weight_lower (A := siftedSet A z) (P := primeSquareWindow z U)
    (w := richertWeight k k₂ z y) hlam (fun _ _ => richertWeight_le_lambda hy)
  rw [richert_sum_identity] at hraw
  simp_rw [divisible_sifted_comm] at hraw
  have hq : (∑ p ∈ primeSquareWindow z U, ((siftedSet (divisibleSet A (p^2)) z).card : ℝ)) ≤
      ∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (Sifted z) (divisibleSet A (p^2)))
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hq hlam) _).trans hraw

theorem clean_richert_sum_le_squarefree_count {A : Finset ℕ} {k : ℕ} {k₂ z y U : ℝ}
    (hz : 2<z) (hy : 1<y) (hlam : 0≤(k:ℝ)+1-k₂)
    (hpos : ∀ a ∈ A, 0<a) (hmax : ∀ a ∈ A, (a:ℝ)≤U)
    (hsize : ∀ a ∈ A, Real.log a ≤ k₂*Real.log y) :
    (∑ a ∈ cleanSiftedSet A z U, richertWeight k k₂ z y a) ≤
      ((k:ℝ)+1-k₂)*(oddSquarefreeAlmostPrimeSet A k).card := by
  classical
  have hpoint : ∀ a ∈ cleanSiftedSet A z U, richertWeight k k₂ z y a ≤
      if OddSquarefreeAlmostPrime k a then (k:ℝ)+1-k₂ else 0 := by
    intro a ha
    by_cases hg : OddSquarefreeAlmostPrime k a
    · rw [if_pos hg]
      exact richertWeight_le_lambda hy
    · rw [if_neg hg]
      by_contra hw
      have hwa : 0 < richertWeight k k₂ z y a := lt_of_not_ge hw
      have haA := cleanSiftedSet_subset ha
      have hsift := (Finset.mem_filter.mp (mem_removePrimeSquares.mp ha).1).2
      have hsf := cleanSiftedSet_squarefree hpos hmax ha
      apply hg
      refine ⟨sifted_odd hz hsift,hsf,?_⟩
      apply positive_richertWeight_implies_almostPrime (hpos a haA) hy hsift ?_ (hsize a haA) hwa
      intro p hp hd
      exact Nat.squarefree_iff_prime_squarefree.mp hsf p (mem_primeWindow.mp hp).1
        (by simpa only [pow_two] using hd)
  have hsum := Finset.sum_le_sum hpoint
  rw [sum_predicate_indicator] at hsum
  have hsub : (cleanSiftedSet A z U).filter (OddSquarefreeAlmostPrime k) ⊆
      oddSquarefreeAlmostPrimeSet A k := by
    intro a ha
    obtain ⟨hc,hg⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨cleanSiftedSet_subset hc,hg⟩
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Finset.card_le_card hsub) hlam)

theorem squarefree_richert_finite_counting {A : Finset ℕ} {k : ℕ} {k₂ z y U : ℝ}
    (hz : 2<z) (hy : 1<y) (hlam : 0≤(k:ℝ)+1-k₂)
    (hpos : ∀ a ∈ A, 0<a) (hmax : ∀ a ∈ A, (a:ℝ)≤U)
    (hsize : ∀ a ∈ A, Real.log a ≤ k₂*Real.log y) :
    ((k:ℝ)+1-k₂)*(siftedSet A z).card -
      (∑ p ∈ primeWindow z y, logWeight y p*(siftedSet (divisibleSet A p) z).card) -
      ((k:ℝ)+1-k₂)*(∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ)) ≤
      ((k:ℝ)+1-k₂)*(oddSquarefreeAlmostPrimeSet A k).card :=
  (full_square_richert_lower hy hlam).trans
    (clean_richert_sum_le_squarefree_count hz hy hlam hpos hmax hsize)

theorem squarefree_richert_counting_rpow {A : Finset ℕ} {k : ℕ} {X k₁ k₂ : ℝ}
    (hz : 2 < X^(1/k₁)) (hX : 1<X) (hk : 0<k) (hk₂ : 0<k₂)
    (hlam : 0≤(k:ℝ)+1-k₂) (hpos : ∀ a ∈ A, 0<a)
    (hmax : ∀ a ∈ A, (a:ℝ)≤X) :
    (((k:ℝ)+1-k₂)/k)*(siftedSet A (X^(1/k₁))).card -
      (1/(k:ℝ))*(∑ p ∈ primeWindow (X^(1/k₁)) (X^(1/k₂)),
        logWeight (X^(1/k₂)) p*(siftedSet (divisibleSet A p) (X^(1/k₁))).card) -
      (((k:ℝ)+1-k₂)/k)*(∑ p ∈ primeSquareWindow (X^(1/k₁)) X,
        ((divisibleSet A (p^2)).card : ℝ)) ≤
      (((k:ℝ)+1-k₂)/k)*(oddSquarefreeAlmostPrimeSet A k).card := by
  obtain ⟨hy,hsize⟩ := richert_size_bound hX hk₂ hpos hmax
  have h := squarefree_richert_finite_counting hz hy hlam hpos hmax hsize
  have hkpos : (0:ℝ)<k := by exact_mod_cast hk
  have hd := div_le_div_of_nonneg_right h hkpos.le
  convert hd using 1 <;> ring

end Subcubic
