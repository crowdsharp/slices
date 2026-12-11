import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Apéry Central-Binomial ζ(3) Alternating Tail Bound |∑_{n=11}^M (5/2) (−1)^{n−1} / (n³ C(2n, n))| ≤ C (`sup_{M >= 11} |(5/2) * sum_{n=11}^M (-1)^(n-1) / (n^3 * binom(2n, n))| <= C  (< 5 / 1877859984 = 2.6626e-9)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ M : ℕ, 11 ≤ M → |((Finset.Icc 11 M).sum (fun n => ((5 : ℝ) / 2) * ((-1 : ℝ) ^ (n - 1)) / (((n : ℝ) ^ 3) * (Nat.choose (2 * n) n : ℝ))))| ≤ C

end SharpBounds

namespace SharpBounds

private theorem alternatingRange (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, a (n+1) ≤ a n) (L n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range L, (-1:ℝ)^i * a (n+i)) ∧
      (∑ i ∈ Finset.range L, (-1:ℝ)^i * a (n+i)) ≤ a n := by
  induction L generalizing n with
  | zero => simp [h0]
  | succ L ih =>
    have hs : (∑ i ∈ Finset.range L, (-1:ℝ)^(i+1)*a (n+(i+1))) =
        -(∑ i ∈ Finset.range L, (-1:ℝ)^i*a (n+1+i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ,show n+(i+1)=n+1+i by omega]
      ring
    simp only [Finset.sum_range_succ',pow_zero,one_mul,add_zero]
    rw [hs]
    have hm := ih (n+1)
    constructor <;> linarith only [hm.1,hm.2,hstep n]

private noncomputable def aperyWeight (n : ℕ) : ℝ :=
  ((5:ℝ)/2) / ((n:ℝ)^3 * (Nat.choose (2*n) n:ℝ))

private theorem aperyWeightNonneg (n : ℕ) : 0 ≤ aperyWeight (11+n) := by
  unfold aperyWeight
  positivity

private theorem aperyWeightStep (i : ℕ) : aperyWeight (11+(i+1)) ≤ aperyWeight (11+i) := by
  let n := 11+i
  have hchoose : Nat.choose (2*n) n ≤ Nat.choose (2*(n+1)) (n+1) := by
    calc
      _ ≤ Nat.choose (2*n+1) n := Nat.choose_le_succ _ _
      _ ≤ _ := by
        rw [show 2*(n+1)=(2*n+1)+1 by omega,Nat.choose_succ_succ]
        omega
  have hpos : (0:ℝ) < (Nat.choose (2*n) n:ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  have hn : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast (show 0<n by dsimp [n]; omega)
  unfold aperyWeight
  change ((5:ℝ)/2) / (((n+1:ℕ):ℝ)^3*(Nat.choose (2*(n+1)) (n+1):ℝ)) ≤
    ((5:ℝ)/2) / ((n:ℝ)^3 * (Nat.choose (2*n) n:ℝ))
  rw [Nat.cast_add,Nat.cast_one]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos hn _) hpos)
  exact mul_le_mul (pow_le_pow_left₀ hn.le (by linarith) 3)
    (by exact_mod_cast hchoose) hpos.le (by positivity)

theorem target_bound : target_pred (5/1877859984 : ℝ) := by
  intro M hM
  have hi : Finset.Icc 11 M = Finset.Ico 11 (M+1) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [hi,Finset.sum_Ico_eq_sum_range]
  let a := fun n => aperyWeight (11+n)
  have hm := alternatingRange a aperyWeightNonneg aperyWeightStep (M+1-11) 0
  have hsum :
      (∑ i ∈ Finset.range (M+1-11), ((5 : ℝ) / 2) * ((-1 : ℝ) ^ (11+i-1)) /
        (((((11+i:ℕ):ℝ)) ^ 3) * (Nat.choose (2*(11+i)) (11+i):ℝ))) =
        ∑ i ∈ Finset.range (M+1-11), (-1:ℝ)^i*a (0+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show 11+i-1=10+i by omega,pow_add]
    norm_num [a,aperyWeight]
    <;> ring
  rw [hsum,abs_of_nonneg hm.1]
  apply hm.2.trans
  have hC : Nat.choose (2*11) 11 = 705432 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 2*11)]
    norm_num [Nat.factorial]
  norm_num [a,aperyWeight,hC]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
