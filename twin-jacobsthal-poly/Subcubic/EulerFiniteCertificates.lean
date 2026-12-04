import Subcubic.EulerTailNumerics
import Mathlib.Tactic.NormNum.Prime

/-! Exact upper certificates for products over the odd primes up to 3722.
The generator supplies rational data; every inequality is checked in Lean. -/
namespace Subcubic
open scoped BigOperators

noncomputable def eulerOddPrimeFactor (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if (2*k+1).Prime then 1+f (2*k+1) else 1

noncomputable def eulerFiniteBlock (f : ℕ → ℝ) (start : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => eulerFiniteBlock f start n * eulerOddPrimeFactor f (start+n+1)

theorem eulerFiniteBlock_add (f : ℕ → ℝ) (start a b : ℕ) :
    eulerFiniteBlock f start (a+b) =
      eulerFiniteBlock f start a * eulerFiniteBlock f (start+a) b := by
  induction b with
  | zero => simp [eulerFiniteBlock]
  | succ b ih =>
    rw [Nat.add_succ, eulerFiniteBlock, ih, eulerFiniteBlock]
    simp only [Nat.add_assoc, mul_assoc]

theorem eulerFiniteBlock_eq_prod (f : ℕ → ℝ) (n : ℕ) :
    eulerFiniteBlock f 0 n = ∏ k ∈ Finset.Icc 1 n, eulerOddPrimeFactor f k := by
  induction n with
  | zero => simp [eulerFiniteBlock]
  | succ n ih =>
    rw [eulerFiniteBlock, Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    simp

theorem euler_block_pair_zero (start : ℕ) :
    eulerFiniteBlock eulerPrimeOneTerm start 0 ≤ (1:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm start 0 ≤ (1:ℝ) := by
  simp [eulerFiniteBlock]

theorem euler_block_pair_composite {start n : ℕ} {a b : ℝ}
    (h : eulerFiniteBlock eulerPrimeOneTerm start n ≤ a ∧
      eulerFiniteBlock eulerPrimeSqrtTerm start n ≤ b)
    (hp : ¬ (2*(start+n+1)+1).Prime) :
    eulerFiniteBlock eulerPrimeOneTerm start (n+1) ≤ a ∧
      eulerFiniteBlock eulerPrimeSqrtTerm start (n+1) ≤ b := by
  simpa only [eulerFiniteBlock, eulerOddPrimeFactor, if_neg hp, mul_one] using h

theorem euler_block_pair_prime {start n : ℕ} {a b A B r : ℝ}
    (h : eulerFiniteBlock eulerPrimeOneTerm start n ≤ a ∧
      eulerFiniteBlock eulerPrimeSqrtTerm start n ≤ b)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : (2*(start+n+1)+1).Prime) (hr : 0 < r)
    (hsq : r^2 ≤ (2*(start+n+1)+1:ℕ))
    (hA : a*(1+2/((2*(start+n+1)+1:ℕ)*((2*(start+n+1)+1:ℕ)-1:ℝ))) ≤ A)
    (hB : b*(1+2/(((2*(start+n+1)+1:ℕ)-1:ℝ)*r)) ≤ B) :
    eulerFiniteBlock eulerPrimeOneTerm start (n+1) ≤ A ∧
      eulerFiniteBlock eulerPrimeSqrtTerm start (n+1) ≤ B := by
  have hpR : (1:ℝ) < (2*(start+n+1)+1:ℕ) := by norm_cast; omega
  have hd : (0:ℝ) < (2*(start+n+1)+1:ℕ)-1 := by linarith
  have hsqrt : r ≤ Real.sqrt (2*(start+n+1)+1:ℕ) :=
    (Real.le_sqrt hr.le (Nat.cast_nonneg _)).mpr hsq
  have hroot : 0 < Real.sqrt (2*(start+n+1)+1:ℕ) := hr.trans_le hsqrt
  have hone : 0 ≤ 1+eulerPrimeOneTerm (2*(start+n+1)+1) := by
    unfold eulerPrimeOneTerm
    positivity
  have hs0 : 0 ≤ 1+eulerPrimeSqrtTerm (2*(start+n+1)+1) := by
    unfold eulerPrimeSqrtTerm
    positivity
  have hsbound : 1+eulerPrimeSqrtTerm (2*(start+n+1)+1) ≤
      1+2/(((2*(start+n+1)+1:ℕ)-1:ℝ)*r) := by
    unfold eulerPrimeSqrtTerm
    apply add_le_add_left
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hd hr)
      (mul_le_mul_of_nonneg_left hsqrt hd.le)
  simp only [eulerFiniteBlock, eulerOddPrimeFactor, if_pos hp]
  constructor
  · exact (mul_le_mul_of_nonneg_right h.1 hone).trans hA
  · exact (mul_le_mul h.2 hsbound hs0 hb).trans hB

theorem euler_block_pair_join {start len : ℕ} {a b c d A B : ℝ}
    (h : eulerFiniteBlock eulerPrimeOneTerm 0 start ≤ a ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 0 start ≤ b)
    (hb : eulerFiniteBlock eulerPrimeOneTerm start len ≤ c ∧
      eulerFiniteBlock eulerPrimeSqrtTerm start len ≤ d)
    (hc : 0 ≤ eulerFiniteBlock eulerPrimeOneTerm start len)
    (hd : 0 ≤ eulerFiniteBlock eulerPrimeSqrtTerm start len)
    (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hA : a*c ≤ A) (hB : b*d ≤ B) :
    eulerFiniteBlock eulerPrimeOneTerm 0 (start+len) ≤ A ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 0 (start+len) ≤ B := by
  simp only [eulerFiniteBlock_add, Nat.zero_add]
  exact ⟨(mul_le_mul h.1 hb.1 hc ha).trans hA,
    (mul_le_mul h.2 hb.2 hd hb0).trans hB⟩

theorem eulerPrimeOneTerm_nonneg (p : ℕ) : 0 ≤ eulerPrimeOneTerm p := by
  by_cases hp : 1 < p
  · have h : (1:ℝ) < p := by exact_mod_cast hp
    have hs : (0:ℝ) ≤ (p:ℝ)-1 := by linarith
    unfold eulerPrimeOneTerm
    positivity
  · have he : p=0 ∨ p=1 := by omega
    rcases he with rfl | rfl <;> norm_num [eulerPrimeOneTerm]

theorem eulerPrimeSqrtTerm_nonneg (p : ℕ) : 0 ≤ eulerPrimeSqrtTerm p := by
  by_cases hp : 1 < p
  · have h : (1:ℝ) < p := by exact_mod_cast hp
    have hs : (0:ℝ) ≤ (p:ℝ)-1 := by linarith
    unfold eulerPrimeSqrtTerm
    positivity
  · have he : p=0 ∨ p=1 := by omega
    rcases he with rfl | rfl <;> norm_num [eulerPrimeSqrtTerm]

theorem eulerFiniteBlock_nonneg {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p)
    (start n : ℕ) : 0 ≤ eulerFiniteBlock f start n := by
  induction n with
  | zero => norm_num [eulerFiniteBlock]
  | succ n ih =>
    rw [eulerFiniteBlock]
    apply mul_nonneg ih
    unfold eulerOddPrimeFactor
    split_ifs <;> linarith [hf (2*(start+n+1)+1)]

attribute [irreducible] eulerFiniteBlock eulerOddPrimeFactor
end Subcubic
