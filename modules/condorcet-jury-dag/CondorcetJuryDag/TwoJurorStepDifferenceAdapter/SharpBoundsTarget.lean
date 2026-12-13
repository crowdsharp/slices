import CondorcetJuryDag.Specs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace CondorcetJuryDag.TwoJurorStepDifferenceAdapter
open CondorcetJuryDag.Specs

private noncomputable def weight (p : ℝ) (n k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private noncomputable def tail (p : ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k n, weight p n i

private theorem weight_above (p : ℝ) {n k : ℕ} (h : n < k) : weight p n k = 0 := by
  simp [weight, Nat.choose_eq_zero_of_lt h]

private theorem weight_step (p : ℝ) (n j : ℕ) (hj : j ≤ n) :
    weight p (n + 1) (j + 1) =
      (1 - p) * weight p n (j + 1) + p * weight p n j := by
  by_cases h : j = n
  · subst j
    simp [weight, Nat.choose_eq_zero_of_lt, pow_succ, mul_comm]
  · have hexp : n - j = n - (j + 1) + 1 := by omega
    unfold weight
    rw [Nat.choose_succ_succ', Nat.cast_add, show n + 1 - (j + 1) = n - j by omega, hexp]
    rw [pow_succ p j, pow_succ (1 - p) (n - (j + 1))]
    ring

private theorem sum_shift (g : ℕ → ℝ) (a b : ℕ) :
    (∑ k ∈ Finset.Icc (a + 1) (b + 1), g (k - 1)) = ∑ k ∈ Finset.Icc a b, g k := by
  have h := Finset.sum_Ico_add' (fun k => g (k - 1)) a (b + 1) 1
  simpa only [Nat.add_sub_cancel, Finset.Ico_add_one_right_eq_Icc] using h.symm

private theorem tail_step (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    tail p (n + 1) (k + 1) = (1 - p) * tail p n (k + 1) + p * tail p n k := by
  unfold tail
  calc
    _ = ∑ i ∈ Finset.Icc (k + 1) (n + 1), ((1 - p) * weight p n i + p * weight p n (i - 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have h := weight_step p n (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at h
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_shift,
        Finset.sum_Icc_succ_top (by omega), weight_above p (Nat.lt_succ_self n), add_zero]

private theorem tail_split (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    tail p n k = weight p n k + tail p n (k + 1) := by
  unfold tail
  simp only [← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _

theorem two_juror_step_diff_ok : TwoJurorStepDifferenceAdapterSpec := by
  intro m p
  let n := 2 * m + 1
  change tail p (2 * (m + 1) + 1) (m + 2) - tail p n (m + 1) =
    (Nat.choose n m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (2 * p - 1)
  rw [show 2 * (m + 1) + 1 = (n + 1) + 1 by dsimp [n]; omega,
    tail_step p (n + 1) (m + 1) (by dsimp [n]; omega),
    tail_step p n (m + 1) (by dsimp [n]; omega),
    tail_step p n m (by dsimp [n]; omega),
    tail_split p n m (by dsimp [n]; omega)]
  have h := tail_split p n (m + 1) (by dsimp [n]; omega)
  have ht : tail p n (m + 2) = tail p n (m + 1) - weight p n (m + 1) := by linarith only [h]
  rw [ht]
  unfold weight
  rw [show Nat.choose n (m + 1) = Nat.choose n m from Nat.choose_symm_half m,
    show n - (m + 1) = m by dsimp [n]; omega, show n - m = m + 1 by dsimp [n]; omega]
  simp only [pow_succ (1 - p) m, pow_succ p m]
  ring
#print axioms two_juror_step_diff_ok
end CondorcetJuryDag.TwoJurorStepDifferenceAdapter
