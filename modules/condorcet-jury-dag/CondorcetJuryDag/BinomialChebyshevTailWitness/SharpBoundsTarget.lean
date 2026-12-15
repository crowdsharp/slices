import CondorcetJuryDag.Specs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace CondorcetJuryDag.BinomialChebyshevTailWitness
open CondorcetJuryDag.Specs

private noncomputable def weight (p : ℝ) (n k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private theorem mass (p : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), weight p n k) = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  simpa only [weight, mul_assoc, mul_comm, mul_left_comm] using h.symm

private theorem weighted_shift (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1 + 1), (k : ℝ) * weight p (n + 1) k * f k) =
      ((n + 1 : ℕ) : ℝ) * p * ∑ k ∈ Finset.range (n + 1), weight p n k * f (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have hchoose : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast ((Nat.mul_comm (k + 1) _).trans (Nat.add_one_mul_choose_eq n k).symm)
  unfold weight
  rw [show n + 1 - (k + 1) = n - k by omega, pow_succ p k]
  linear_combination (p ^ k * p * (1 - p) ^ (n - k) * f (k + 1)) * hchoose

private theorem moment (p : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * weight p n k) = (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ n =>
    simpa only [mul_one, mass] using weighted_shift p n (fun _ => 1)

private theorem secondMoment (p : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1 + 1), (k : ℝ) * weight p (n + 1) k * (k : ℝ)) =
      ((n + 1 : ℕ) : ℝ) * p * ((n : ℝ) * p + 1) := by
  rw [weighted_shift p n (fun k => (k : ℝ))]
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finset.sum_add_distrib, mass]
  simp_rw [mul_comm (weight p n _)]
  rw [moment]

private theorem centeredMoment (p : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1 + 1), weight p (n + 1) k *
      ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * p) ^ 2) =
      ((n + 1 : ℕ) : ℝ) * p * (1 - p) := by
  let mean : ℝ := ((n + 1 : ℕ) : ℝ) * p
  change (∑ k ∈ Finset.range (n + 1 + 1), weight p (n + 1) k * ((k : ℝ) - mean) ^ 2) =
    mean * (1 - p)
  calc
    _ = (∑ k ∈ Finset.range (n + 1 + 1), (k : ℝ) * weight p (n + 1) k * (k : ℝ)) -
        (2 * mean) * (∑ k ∈ Finset.range (n + 1 + 1), (k : ℝ) * weight p (n + 1) k) +
        mean ^ 2 * (∑ k ∈ Finset.range (n + 1 + 1), weight p (n + 1) k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [secondMoment, moment, mass]
      dsimp [mean]
      push_cast
      ring

theorem binomial_chebyshev_tail_ok : BinomialChebyshevTailWitnessSpec := by
  intro m p hp hp₁
  let N : ℕ := 2 * m + 1
  let gap : ℝ := (N : ℝ) * (p - 1 / 2)
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_pos (2 * m))
  have hgap : 0 < gap := mul_pos hN (sub_pos.mpr hp)
  have hmass := Finset.sum_range_add_sum_Ico (weight p N)
    (show m + 1 ≤ N + 1 by dsimp [N]; omega)
  rw [Finset.Ico_add_one_right_eq_Icc, mass] at hmass
  change (∑ k ∈ Finset.range (m + 1), weight p N k) + condorcetAcc m p = 1 at hmass
  have htail : 1 - condorcetAcc m p = ∑ k ∈ Finset.range (m + 1), weight p N k := by
    linarith only [hmass]
  have hbound : gap ^ 2 * (∑ k ∈ Finset.range (m + 1), weight p N k) ≤ (N : ℝ) * p * (1 - p) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ Finset.range (m + 1), weight p N k * ((k : ℝ) - (N : ℝ) * p) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ m := by have := Finset.mem_range.mp hk; omega
        have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk'
        have hcast : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (rfl : N = 2 * m + 1)
        have hdist : gap ≤ (N : ℝ) * p - (k : ℝ) := by
          dsimp [gap]
          rw [hcast]
          linarith only [hkR]
        have hsquare := (sq_le_sq₀ hgap.le (hgap.le.trans hdist)).2 hdist
        have hsquare' : gap ^ 2 ≤ ((k : ℝ) - (N : ℝ) * p) ^ 2 := by
          convert hsquare using 1 <;> ring
        have hweight : 0 ≤ weight p N k := by
          unfold weight
          have hp0 : 0 ≤ p := by linarith
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
            (pow_nonneg (sub_nonneg.mpr hp₁.le) _)
        simpa only [mul_comm (gap ^ 2)] using mul_le_mul_of_nonneg_left hsquare' hweight
      _ ≤ ∑ k ∈ Finset.range (N + 1), weight p N k * ((k : ℝ) - (N : ℝ) * p) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by dsimp [N]; omega)
        · intro k hk _
          unfold weight
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (by linarith) _)) (pow_nonneg (sub_nonneg.mpr hp₁.le) _)) (sq_nonneg _)
      _ = _ := centeredMoment p (2 * m)
  rw [htail]
  apply (le_div_iff₀ (mul_pos hN (pow_pos (sub_pos.mpr hp) 2))).2
  apply (mul_le_mul_iff_right₀ hN).mp
  convert hbound using 1 <;> (try dsimp [gap]) <;> ring
#print axioms binomial_chebyshev_tail_ok
end CondorcetJuryDag.BinomialChebyshevTailWitness
