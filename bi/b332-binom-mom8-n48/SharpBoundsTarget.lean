import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/- @donor: binomial-eighth-moment | Exact eighth moment of the binomial coefficients -/
namespace CrowdSharp.BinomialEighthMoment

theorem sum_choose_product (n r : ℕ) (hr : r ≤ n) :
    ∑ k ∈ Finset.range (n+1), Nat.choose n k * Nat.choose k r =
      Nat.choose n r * 2^(n-r) := by
  let f (k : ℕ) := Nat.choose n k * Nat.choose k r
  have hzero : (∑ k ∈ Finset.range r, f k) = 0 := by
    exact Finset.sum_eq_zero (fun i hi => by
      simp only [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), Nat.mul_zero])
  change (∑ k ∈ Finset.range (n+1), f k) = _
  rw [show n+1=r+(n-r+1) by omega, Finset.sum_range_add, hzero, zero_add]
  calc
    _ = ∑ k ∈ Finset.range (n-r+1), Nat.choose n r * Nat.choose (n-r) k := by
      exact Finset.sum_congr rfl (fun k _ => by
        simp only [f, Nat.choose_mul (Nat.le_add_right r k), Nat.add_sub_cancel_left])
    _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_choose]

theorem pow_eight_choose (k : ℕ) :
    (k : ℝ)^8 =
      (Nat.choose k 1 : ℝ) + 254 * (Nat.choose k 2 : ℝ) +
      5796 * (Nat.choose k 3 : ℝ) + 40824 * (Nat.choose k 4 : ℝ) +
      126000 * (Nat.choose k 5 : ℝ) + 191520 * (Nat.choose k 6 : ℝ) +
      141120 * (Nat.choose k 7 : ℝ) +
      40320 * (Nat.choose k 8 : ℝ) := by
  by_cases hk : 8 ≤ k
  · have cast_desc (r : ℕ) : (k.descFactorial r : ℝ) =
        (r.factorial : ℝ) * (k.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k r
    have h1 := cast_desc 1
    have h2 := cast_desc 2
    have h3 := cast_desc 3
    have h4 := cast_desc 4
    have h5 := cast_desc 5
    have h6 := cast_desc 6
    have h7 := cast_desc 7
    have h8 := cast_desc 8
    norm_num only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.cast_mul,
      Nat.sub_zero,Nat.cast_one,Nat.factorial_succ,Nat.factorial_zero,Nat.mul_one,
      Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 3 ≤ k by omega),Nat.cast_sub (show 4 ≤ k by omega),Nat.cast_sub (show 5 ≤ k by omega),Nat.cast_sub (show 6 ≤ k by omega),Nat.cast_sub (show 7 ≤ k by omega)] at h1 h2 h3 h4 h5 h6 h7 h8
    linear_combination h1 + 127*h2 + 966*h3 + 1701*h4 + 1050*h5 + 266*h6 + 28*h7 + h8
  · have hsmall : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

theorem eighth_moment (n : ℕ) (hn : 8 ≤ n) :
    ∑ k ∈ Finset.range (n+1), (k : ℝ)^8 * (Nat.choose n k : ℝ) =
      (Nat.choose n 1 : ℝ) * 2^(n-1) + 254 * ((Nat.choose n 2 : ℝ) * 2^(n-2)) +
      5796 * ((Nat.choose n 3 : ℝ) * 2^(n-3)) + 40824 * ((Nat.choose n 4 : ℝ) * 2^(n-4)) +
      126000 * ((Nat.choose n 5 : ℝ) * 2^(n-5)) + 191520 * ((Nat.choose n 6 : ℝ) * 2^(n-6)) +
      141120 * ((Nat.choose n 7 : ℝ) * 2^(n-7)) +
      40320 * ((Nat.choose n 8 : ℝ) * 2^(n-8)) := by
  have hcast (r : ℕ) (hr : r ≤ n) :
      ∑ k ∈ Finset.range (n+1), (Nat.choose k r : ℝ) * (Nat.choose n k : ℝ) =
        (Nat.choose n r : ℝ) * 2^(n-r) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (Nat.choose n k : ℝ) * (Nat.choose k r : ℝ) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := by exact_mod_cast sum_choose_product n r hr
  simp_rw [pow_eight_choose, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcast 1 (by omega),hcast 2 (by omega),hcast 3 (by omega),hcast 4 (by omega),hcast 5 (by omega),hcast 6 (by omega),hcast 7 (by omega),hcast 8 hn]

end CrowdSharp.BinomialEighthMoment

example : (∑ k ∈ Finset.range (8 + 1), (k : ℝ)^8 * (Nat.choose 8 k : ℝ)) = 136761984 := by
  rw [CrowdSharp.BinomialEighthMoment.eighth_moment 8 (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b332-binom-mom8-n48/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 8th Moment M_8(48) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (48 + 1), ((k : ℝ) ^ 8) * ((Nat.choose 48 k) : ℝ))

theorem target_bound : target_pred (51955295376158860209291264) := by
  unfold target_pred
  rw [CrowdSharp.BinomialEighthMoment.eighth_moment _ (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
