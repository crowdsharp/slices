import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Basic predicates use Mathlib's prime factorization, not an unverified oracle. -/
namespace Goldbach

def bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length

def littleOmega (n : ℕ) : ℕ := n.primeFactors.card

/-- Positivity excludes the artificial factor count of zero. -/
def AlmostPrime (r n : ℕ) : Prop := 0 < n ∧ bigOmega n ≤ r

/-- The structural conclusion common to the paper's theorems. -/
def GoodPair (N a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = N ∧ Squarefree (a * b)

theorem goodPair_coprime {N a b : ℕ} (h : GoodPair N a b) : a.Coprime b :=
  Nat.coprime_of_squarefree_mul h.2.2.2

theorem goodPair_squarefree_left {N a b : ℕ} (h : GoodPair N a b) :
    Squarefree a := h.2.2.2.of_mul_left

theorem goodPair_squarefree_right {N a b : ℕ} (h : GoodPair N a b) :
    Squarefree b := h.2.2.2.of_mul_right

theorem goodPair_symm {N a b : ℕ} (h : GoodPair N a b) : GoodPair N b a := by
  simpa only [GoodPair, add_comm b a, mul_comm b a] using
    (show 0 < b ∧ 0 < a ∧ a + b = N ∧ Squarefree (a * b) from
      ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩)

theorem bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  have h := (Nat.perm_primeFactorsList_mul ha hb).length_eq
  simpa only [bigOmega, List.length_append] using h

theorem littleOmega_eq_bigOmega {n : ℕ} (h : Squarefree n) :
    littleOmega n = bigOmega n := by
  unfold littleOmega bigOmega
  rw [← Nat.toFinset_factors]
  exact List.toFinset_card_of_nodup h.nodup_primeFactorsList

theorem bigOmega_pos {n : ℕ} (hn : 1 < n) : 1 ≤ bigOmega n := by
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  cases h : n.primeFactorsList with
  | nil => simp [h] at hprod; omega
  | cons p ps => simp [bigOmega, h]

theorem positive_counts_six {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x + y ≤ 6) : (x ≤ 3 ∧ y ≤ 5) ∨ (y ≤ 3 ∧ x ≤ 5) := by omega

theorem positive_counts_five {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x + y ≤ 5) : (x ≤ 2 ∧ y ≤ 4) ∨ (y ≤ 2 ∧ x ≤ 4) := by omega

/-- The unordered P3 + P5 consequence is for the SAME total-count witness. -/
theorem six_implies_P3_P5 {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (h : bigOmega (a * b) ≤ 6) :
    (AlmostPrime 3 a ∧ AlmostPrime 5 b) ∨
      (AlmostPrime 3 b ∧ AlmostPrime 5 a) := by
  rw [bigOmega_mul (by omega) (by omega)] at h
  rcases positive_counts_six (bigOmega_pos ha) (bigOmega_pos hb) h with h | h
  · exact Or.inl ⟨⟨by omega, h.1⟩, ⟨by omega, h.2⟩⟩
  · exact Or.inr ⟨⟨by omega, h.1⟩, ⟨by omega, h.2⟩⟩

theorem five_implies_P2_P4 {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (h : bigOmega (a * b) ≤ 5) :
    (AlmostPrime 2 a ∧ AlmostPrime 4 b) ∨
      (AlmostPrime 2 b ∧ AlmostPrime 4 a) := by
  rw [bigOmega_mul (by omega) (by omega)] at h
  rcases positive_counts_five (bigOmega_pos ha) (bigOmega_pos hb) h with h | h
  · exact Or.inl ⟨⟨by omega, h.1⟩, ⟨by omega, h.2⟩⟩
  · exact Or.inr ⟨⟨by omega, h.1⟩, ⟨by omega, h.2⟩⟩

/-- Inserting the isolated factor 2 costs exactly one prime factor. -/
theorem bigOmega_twice {a : ℕ} (ha : a ≠ 0) :
    bigOmega (2 * a) = 1 + bigOmega a := by
  rw [bigOmega_mul (by decide) ha]
  norm_num [bigOmega, Nat.primeFactorsList_prime Nat.prime_two]

/-- Avoiding prime squares in the PRODUCT enforces both coprimality and squarefreeness. -/
theorem goodPair_of_no_prime_square {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = N) (h : ∀ p : ℕ, p.Prime → ¬ p * p ∣ a * b) : GoodPair N a b := by
  exact ⟨ha, hb, hs, Nat.squarefree_iff_prime_squarefree.mpr h⟩

/-- Transfer squarefreeness and coprimality through the parity bucket. -/
theorem goodPair_odd_bucket {N α b : ℕ} (hα : 0 < α) (hb : 0 < b)
    (hs : 2 * α + b = N) (hsq : Squarefree (α*b))
    (hodd : (α*b).Coprime 2) : GoodPair N (2*α) b := by
  have htwo : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
  have hsq' : Squarefree (2*(α*b)) :=
    (Nat.squarefree_mul hodd.symm).mpr ⟨htwo, hsq⟩
  refine ⟨by omega, hb, hs, ?_⟩
  simpa only [mul_assoc] using hsq'

theorem odd_bucket_total_count {α b R : ℕ} (hα : α ≠ 0) (hb : b ≠ 0)
    (h : bigOmega (α*b) ≤ R) : bigOmega ((2*α)*b) ≤ R+1 := by
  rw [mul_assoc, bigOmega_twice (mul_ne_zero hα hb)]
  omega

/-- Symmetric individual bounds require a separate certificate: total six alone is insufficient. -/
theorem six_does_not_imply_both_four :
    ¬ (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x+y ≤ 6 → x ≤ 4 ∧ y ≤ 4) := by
  intro h
  have h15 := h 1 5 (by omega) (by omega) (by omega)
  omega

end Goldbach
