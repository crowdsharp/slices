import Goldbach.JointTargetExtraction

/-! Exact prime-square detection in a product. Common factors take priority:
primes dividing N need no additional component-square charge. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ProductCRT

def productSquarePenalty (Q : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ q ∈ Q, if q^2 ∣ a*b then 1 else 0

theorem prime_square_dvd_product_iff {q a b : ℕ} (hp : q.Prime) :
    q^2 ∣ a*b ↔ q^2 ∣ a ∨ q^2 ∣ b ∨ (q ∣ a ∧ q ∣ b) := by
  constructor
  · intro h
    by_cases ha : q ∣ a
    · by_cases hb : q ∣ b
      · exact Or.inr (Or.inr ⟨ha,hb⟩)
      · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_right h)
    · exact Or.inr (Or.inl (((hp.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_left h))
  · rintro (h | h | ⟨ha,hb⟩)
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
    · simpa only [pow_two] using mul_dvd_mul ha hb

theorem product_square_iff_of_dvd_total {N c a q : ℕ} (hp : q.Prime)
    (hc : c.Coprime q) (hN : q ∣ N) (hw : c*a ≤ N) :
    q^2 ∣ a*(N-c*a) ↔ q ∣ a := by
  have he : q ∣ a ↔ q ∣ N-c*a := by
    simpa only [pow_one] using prime_power_sides_equivalent (k:=1) hc (by simpa using hN) hw
  constructor
  · intro h
    have hq : q ∣ a*(N-c*a) := (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans h
    rcases hp.dvd_mul.mp hq with ha | hb
    · exact ha
    · exact he.mpr hb
  · intro ha
    simpa only [pow_two] using mul_dvd_mul ha (he.mp ha)

theorem product_square_iff_of_not_dvd_total {N c a q : ℕ} (hp : q.Prime)
    (hN : ¬q ∣ N) (hw : c*a ≤ N) :
    q^2 ∣ a*(N-c*a) ↔ q^2 ∣ a ∨ q^2 ∣ N-c*a := by
  rw [prime_square_dvd_product_iff hp]
  constructor
  · rintro (ha | hb | ⟨ha,hb⟩)
    · exact Or.inl ha
    · exact Or.inr hb
    · exact False.elim (hN ((common_factor_iff_divisor_N N c a q hw).mp ⟨ha,hb⟩).1)
  · rintro (ha | hb)
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)

theorem productSquarePenalty_nonneg (Q : Finset ℕ) (a b : ℕ) :
    0 ≤ productSquarePenalty Q a b := by
  apply Finset.sum_nonneg
  intro q hq
  split_ifs <;> norm_num

theorem productSquarePenalty_ordered (N c a : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hc : ∀ q ∈ Q, c.Coprime q) (hw : c*a ≤ N) :
    productSquarePenalty Q a (N-c*a) =
      squarePenalty (Q.filter (fun q => ¬q ∣ N)) a (N-c*a)+commonPenalty Q a (N-c*a) := by
  rw [productSquarePenalty, squarePenalty, commonPenalty, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hN : q ∣ N
  · simp only [product_square_iff_of_dvd_total (hQ q hq) (hc q hq) hN hw,
      common_factor_iff_divisor_N N c a q hw, hN, not_true_eq_false, if_false, true_and, zero_add]
  · simp only [product_square_iff_of_not_dvd_total (hQ q hq) hN hw,
      common_factor_iff_divisor_N N c a q hw, hN, not_false_eq_true, if_true, false_and, if_false, add_zero]

theorem productSquarePenalty_canonical (N c a b : ℕ) (P : Finset ℕ)
    (hbdef : b=N-c*a) (hc : ∀ q ∈ deletionPrimeWindow N P, c.Coprime q)
    (hw : c*a ≤ N) (ha : 0 < a) (hb : 0 < b) (haN : a ≤ N) (hbN : b ≤ N) :
    productSquarePenalty (deletionPrimeWindow N P) a b =
      squarePenalty ((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)) a b+
      commonPenalty (deletionPrimeWindow N P) a b := by
  have he := productSquarePenalty_ordered N c a (deletionPrimeWindow N P)
    (fun q hq => (mem_deletionPrimeWindow.mp hq).2.1) hc hw
  rw [← hbdef] at he
  rw [he]
  congr 1
  symm
  apply Finset.sum_subset
  · intro q hq
    exact Finset.mem_filter.mpr ⟨squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1,
      (Finset.mem_filter.mp hq).2⟩
  · intro q hq hnot
    have hbad : ¬ (q^2 ∣ a ∨ q^2 ∣ b) := by
      intro h
      have hle : q^2 ≤ N := by
        rcases h with h | h
        · exact (Nat.le_of_dvd ha h).trans haN
        · exact (Nat.le_of_dvd hb h).trans hbN
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,hle⟩,
        (Finset.mem_filter.mp hq).2⟩)
    exact if_neg hbad

theorem squarefree_of_productSquarePenalty_lt_one (Q : Finset ℕ) (a b : ℕ)
    (hcover : ∀ q, q.Prime → q^2 ∣ a*b → q ∈ Q)
    (hsmall : productSquarePenalty Q a b < 1) : Squarefree (a*b) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hp hd
  have hd' : q^2 ∣ a*b := by simpa only [pow_two] using hd
  have h := Finset.single_le_sum (f:=fun q => if q^2 ∣ a*b then (1 : ℝ) else 0)
    (fun q _ => by dsimp only; split_ifs <;> norm_num) (hcover q hp hd')
  have hle : 1 ≤ productSquarePenalty Q a b := by simpa only [if_pos hd'] using h
  linarith

end SelbergCounting
end Goldbach
