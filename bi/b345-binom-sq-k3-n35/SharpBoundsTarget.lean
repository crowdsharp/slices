import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/- @donor: weighted-squared-binomial-third-moment | Vandermonde exact cubic moment -/
namespace CrowdSharp.CubicallyWeightedSquaredBinomial

theorem sum_choose_weight (n r : ℕ) (hr : r ≤ n) :
    (∑ k ∈ Finset.range (n+1), Nat.choose k r * (Nat.choose n k)^2) =
      Nat.choose n r * Nat.choose (n-r+n) (n-r) := by
  let f (k : ℕ) := Nat.choose k r * (Nat.choose n k)^2
  have hz : (∑ k ∈ Finset.range r, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), zero_mul]
  change (∑ k ∈ Finset.range (n+1), f k) = _
  rw [show n+1=r+(n-r+1) by omega, Finset.sum_range_add, hz, zero_add]
  calc
    _ = ∑ j ∈ Finset.range (n-r+1),
        Nat.choose n r * (Nat.choose (n-r) j * Nat.choose n (n-r-j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : r+j ≤ n := by have := Finset.mem_range.mp hj; omega
      dsimp only [f]
      rw [pow_two, ← mul_assoc, mul_comm (Nat.choose (r+j) r),
        Nat.choose_mul (Nat.le_add_right r j), Nat.add_sub_cancel_left, mul_assoc]
      rw [← Nat.choose_symm hjn, Nat.sub_add_eq]
    _ = _ := by
      rw [← Finset.mul_sum, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem pow_three_choose (k : ℕ) :
    (k : ℝ)^3 = (Nat.choose k 1 : ℝ) + 6 * (Nat.choose k 2 : ℝ) + 6 * (Nat.choose k 3 : ℝ) := by
  by_cases hk : 3 ≤ k
  · have cast_desc (r : ℕ) : (k.descFactorial r : ℝ) =
        (r.factorial : ℝ) * (k.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k r
    have h1 := cast_desc 1
    have h2 := cast_desc 2
    have h3 := cast_desc 3
    norm_num only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
      Nat.sub_zero, Nat.cast_one, Nat.factorial_succ, Nat.factorial_zero, Nat.mul_one,
      Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega)] at h1 h2 h3
    linear_combination h1 + 3*h2 + h3
  · interval_cases k <;> norm_num [Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

theorem third_moment (n : ℕ) (hn : 3 ≤ n) :
    (∑ k ∈ Finset.range (n+1), (k : ℝ)^3 * (Nat.choose n k : ℝ)^2) =
      (Nat.choose n 1 : ℝ) * (Nat.choose (n-1+n) (n-1) : ℝ) +
      6 * ((Nat.choose n 2 : ℝ) * (Nat.choose (n-2+n) (n-2) : ℝ)) +
      6 * ((Nat.choose n 3 : ℝ) * (Nat.choose (n-3+n) (n-3) : ℝ)) := by
  have hcast (r : ℕ) (hr : r ≤ n) :
      (∑ k ∈ Finset.range (n+1), (Nat.choose k r : ℝ) * (Nat.choose n k : ℝ)^2) =
        (Nat.choose n r : ℝ) * (Nat.choose (n-r+n) (n-r) : ℝ) := by
    exact_mod_cast sum_choose_weight n r hr
  simp_rw [pow_three_choose, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcast 1 (by omega), hcast 2 (by omega), hcast 3 hn]

end CrowdSharp.CubicallyWeightedSquaredBinomial


example : (∑ k ∈ Finset.range (3+1), (k : ℝ)^3 * (Nat.choose 3 k : ℝ)^2) = 108 := by
  rw [CrowdSharp.CubicallyWeightedSquaredBinomial.third_moment 3 (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b345-binom-sq-k3-n35/ (exclude .lake/) -/


namespace SharpBounds

/-- Weighted Squared Binomial Σ k^3 C(35, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (35 + 1), ((k : ℝ) ^ 3) * (((Nat.choose 35 k) : ℝ) ^ 2))

theorem target_bound : target_pred (627389564529054717117000) := by
  unfold target_pred
  rw [CrowdSharp.CubicallyWeightedSquaredBinomial.third_moment _ (by decide)]
  have h1 : Nat.choose (35-1+35) (35-1) = 56093138908331422716 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have h2 : Nat.choose (35-2+35) (35-2) = 27640097433090845976 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have h3 : Nat.choose (35-3+35) (35-3) = 13413576695470557606 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h1,h2,h3]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
