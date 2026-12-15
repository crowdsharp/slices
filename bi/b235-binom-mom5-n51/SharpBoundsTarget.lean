import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/- @donor: binomial-fifth-moment | Exact fifth moment of the binomial coefficients -/
namespace CrowdSharp.BinomialMoment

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

theorem pow_five_choose (k : ℕ) :
    (k : ℝ)^5 =
      (Nat.choose k 1 : ℝ) + 30 * (Nat.choose k 2 : ℝ) +
      150 * (Nat.choose k 3 : ℝ) + 240 * (Nat.choose k 4 : ℝ) +
      120 * (Nat.choose k 5 : ℝ) := by
  by_cases hk : 5 ≤ k
  · have cast_desc (r : ℕ) : (k.descFactorial r : ℝ) =
        (r.factorial : ℝ) * (k.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k r
    have h1 := cast_desc 1
    have h2 := cast_desc 2
    have h3 := cast_desc 3
    have h4 := cast_desc 4
    have h5 := cast_desc 5
    norm_num only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.cast_mul,
      Nat.sub_zero,Nat.cast_one,Nat.factorial_succ,Nat.factorial_zero,Nat.mul_one,
      Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 3 ≤ k by omega),Nat.cast_sub (show 4 ≤ k by omega)] at h1 h2 h3 h4 h5
    linear_combination h1 + 15*h2 + 25*h3 + 10*h4 + h5
  · interval_cases k <;> norm_num [Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

theorem fifth_moment (n : ℕ) (hn : 5 ≤ n) :
    ∑ k ∈ Finset.range (n+1), (k : ℝ)^5 * (Nat.choose n k : ℝ) =
      (Nat.choose n 1 : ℝ) * 2^(n-1) + 30 * ((Nat.choose n 2 : ℝ) * 2^(n-2)) +
      150 * ((Nat.choose n 3 : ℝ) * 2^(n-3)) + 240 * ((Nat.choose n 4 : ℝ) * 2^(n-4)) +
      120 * ((Nat.choose n 5 : ℝ) * 2^(n-5)) := by
  have hcast (r : ℕ) (hr : r ≤ n) :
      ∑ k ∈ Finset.range (n+1), (Nat.choose k r : ℝ) * (Nat.choose n k : ℝ) =
        (Nat.choose n r : ℝ) * 2^(n-r) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (Nat.choose n k : ℝ) * (Nat.choose k r : ℝ) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := by exact_mod_cast sum_choose_product n r hr
  simp_rw [pow_five_choose, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcast 1 (by omega),hcast 2 (by omega),hcast 3 (by omega),hcast 4 (by omega),hcast 5 hn]

end CrowdSharp.BinomialMoment

example : (∑ k ∈ Finset.range (5 + 1), (k : ℝ)^5 * (Nat.choose 5 k : ℝ)) = 11000 := by
  rw [CrowdSharp.BinomialMoment.fifth_moment 5 (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b235-binom-mom5-n51/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 5th Moment M_5(51) = Σ k^5 C(51, k) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (51 + 1), ((k : ℝ) ^ 5) * ((Nat.choose 51 k) : ℝ))

theorem target_bound : target_pred (29177767580470685466624) := by
  unfold target_pred
  rw [CrowdSharp.BinomialMoment.fifth_moment _ (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
