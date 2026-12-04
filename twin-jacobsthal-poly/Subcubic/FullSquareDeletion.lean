import Subcubic.EndpointRichert

/-! Finite full prime-square deletion and the weighted inequality (3).
The prime-square window extends to sqrt(U), not merely to the weight cutoff y.
The separate analytic estimate (4) for the loss is not assumed or proved here. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

def removePrimeSquares (A P : Finset ℕ) : Finset ℕ :=
  A.filter (fun a => ∀ p ∈ P, ¬p^2 ∣ a)

theorem mem_removePrimeSquares {A P : Finset ℕ} {a : ℕ} :
    a ∈ removePrimeSquares A P ↔ a ∈ A ∧ ∀ p ∈ P, ¬p^2 ∣ a := by
  classical
  exact Finset.mem_filter

theorem square_deletion_weight_lower {A P : Finset ℕ} {w : ℕ→ℝ} {lam : ℝ}
    (hlam : 0≤lam) (hw : ∀ a ∈ A, w a≤lam) :
    (∑ a ∈ A, w a)-lam*(∑ p ∈ P, ((divisibleSet A (p^2)).card : ℝ)) ≤
      ∑ a ∈ removePrimeSquares A P, w a := by
  classical
  have hpoint : ∀ a ∈ A, w a ≤
      (if ∀ p ∈ P, ¬p^2 ∣ a then w a else 0)+
        lam*∑ p ∈ P, if p^2 ∣ a then (1 : ℝ) else 0 := by
    intro a ha
    have hs : 0≤∑ p ∈ P, if p^2 ∣ a then (1 : ℝ) else 0 := by
      apply Finset.sum_nonneg
      intro p hp
      split_ifs <;> norm_num
    by_cases hc : ∀ p ∈ P, ¬p^2 ∣ a
    · rw [if_pos hc]
      nlinarith only [mul_nonneg hlam hs]
    · rw [if_neg hc, zero_add]
      push_neg at hc
      obtain ⟨p,hp,hd⟩ := hc
      have hone : (1 : ℝ) ≤ ∑ q ∈ P, if q^2 ∣ a then (1 : ℝ) else 0 := by
        have hh := Finset.single_le_sum (s := P) (f := fun q => if q^2 ∣ a then (1 : ℝ) else 0)
          (fun q _ => by dsimp; split_ifs <;> norm_num) hp
        simpa only [if_pos hd] using hh
      exact (hw a ha).trans (by nlinarith only [mul_le_mul_of_nonneg_left hone hlam])
  have hh := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    sum_divisibility_indicators A P (fun p => p^2) (fun _ => 1)] at hh
  simp only [one_mul] at hh
  exact sub_le_iff_le_add.mpr (by simpa only [removePrimeSquares, add_comm] using hh)

noncomputable def cleanSiftedSet (A : Finset ℕ) (z U : ℝ) : Finset ℕ :=
  removePrimeSquares (siftedSet A z) (primeSquareWindow z U)

theorem cleanSiftedSet_subset {A : Finset ℕ} {z U : ℝ} : cleanSiftedSet A z U ⊆ A := by
  classical
  intro a ha
  exact (Finset.mem_filter.mp (mem_removePrimeSquares.mp ha).1).1

theorem cleanSiftedSet_squarefree {A : Finset ℕ} {z U : ℝ}
    (hpos : ∀ a ∈ A, 0<a) (hmax : ∀ a ∈ A, (a : ℝ)≤U)
    {a : ℕ} (ha : a∈cleanSiftedSet A z U) : Squarefree a := by
  classical
  have haA := cleanSiftedSet_subset ha
  obtain ⟨has,hclean⟩ := mem_removePrimeSquares.mp ha
  exact squarefree_of_sifted_and_square_deletion (hpos a haA) (hmax a haA)
    (Finset.mem_filter.mp has).2 hclean

theorem full_square_deletion_richert_lower {A : Finset ℕ} {k₂ ρ z y U : ℝ}
    (hy : 1<y) (hlam : 0≤3-k₂*ρ) :
    (3-k₂*ρ)*(siftedSet A z).card -
      (∑ p ∈ primeWindow z y, logWeight y p*(siftedSet (divisibleSet A p) z).card) -
      (3-k₂*ρ)*(∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ)) ≤
      ∑ a ∈ cleanSiftedSet A z U, richertWeight 2 (k₂*ρ) z y a := by
  classical
  have hw : ∀ a ∈ siftedSet A z, richertWeight 2 (k₂*ρ) z y a ≤ 3-k₂*ρ := by
    intro a ha
    have h := richertWeight_le_lambda (a := a) (k := 2) (k₂ := k₂*ρ) (z := z) hy
    norm_num at h
    exact h
  have hraw := square_deletion_weight_lower (A := siftedSet A z) (P := primeSquareWindow z U)
    (w := richertWeight 2 (k₂*ρ) z y) hlam hw
  rw [richert_sum_identity] at hraw
  simp only [Nat.cast_ofNat, show (2 : ℝ)+1=3 by norm_num] at hraw
  simp_rw [divisible_sifted_comm] at hraw
  have hq : (∑ p ∈ primeSquareWindow z U, ((siftedSet (divisibleSet A (p^2)) z).card : ℝ)) ≤
      ∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (Sifted z) (divisibleSet A (p^2)))
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hq hlam) _).trans hraw

theorem positive_clean_weight_implies_odd_squarefree_P2
    {A : Finset ℕ} {X U k₂ ρ z : ℝ}
    (hpos : ∀ a ∈ A, 0<a) (hmax : ∀ a ∈ A, (a : ℝ)≤U)
    (hX : 1<X) (hk₂ : 0<k₂) (hz : 2<z)
    (hratio : Real.log U/Real.log X≤ρ)
    (hweight : 0<∑ a ∈ cleanSiftedSet A z U, richertWeight 2 (k₂*ρ) z (X^(1/k₂)) a) :
    ∃ a ∈ A, OddSquarefreeAlmostPrime 2 a := by
  classical
  have hex : ∃ a ∈ cleanSiftedSet A z U, 0<richertWeight 2 (k₂*ρ) z (X^(1/k₂)) a := by
    by_contra h
    push_neg at h
    have hh := Finset.sum_nonpos h
    linarith only [hh,hweight]
  obtain ⟨a,ha,hw⟩ := hex
  have haA := cleanSiftedSet_subset ha
  obtain ⟨has,hclean⟩ := mem_removePrimeSquares.mp ha
  exact ⟨a,haA,endpoint_positive_weight_implies_odd_squarefree_P2 (hpos a haA) hX hk₂ hz
    (hmax a haA) hratio (Finset.mem_filter.mp has).2 hclean hw⟩

/-- A positive lower-minus-upper-minus-full-square-loss expression yields an
actual odd squarefree P2 witness, with no assumed witness conclusion. -/
theorem endpoint_sieve_expression_implies_odd_squarefree_P2
    {A : Finset ℕ} {X U k₂ ρ z : ℝ}
    (hpos : ∀ a ∈ A, 0<a) (hmax : ∀ a ∈ A, (a : ℝ)≤U)
    (hX : 1<X) (hk₂ : 0<k₂) (hz : 2<z) (hlam : 0≤3-k₂*ρ)
    (hratio : Real.log U/Real.log X≤ρ)
    (hpositive : 0 < (3-k₂*ρ)*(siftedSet A z).card -
      (∑ p ∈ primeWindow z (X^(1/k₂)), logWeight (X^(1/k₂)) p*
        (siftedSet (divisibleSet A p) z).card) -
      (3-k₂*ρ)*(∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ))) :
    ∃ a ∈ A, OddSquarefreeAlmostPrime 2 a := by
  classical
  exact positive_clean_weight_implies_odd_squarefree_P2 hpos hmax hX hk₂ hz hratio
    (hpositive.trans_le (full_square_deletion_richert_lower
      (Real.one_lt_rpow hX (one_div_pos.mpr hk₂)) hlam))

end Subcubic
