import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Root-discriminant lower bound `|d_K|^{1/n} ≥ B - ε` for totally real number fields of sufficiently large degree `n`. -/
def target_pred (B : ℝ) : Prop :=
  1 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (K : Type) [Field K] [NumberField K],
      N₀ ≤ Module.finrank ℚ K →
      NumberField.InfinitePlace.nrComplexPlaces K = 0 →
      B - ε ≤ ((Int.natAbs (NumberField.discr K) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹))

private theorem logBudget (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 < d)
    (hcut : (4/d)^2 ≤ (n:ℝ)) :
    2*(Real.log (n:ℝ)+1) ≤ d*(n:ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := Real.sqrt (n : ℝ)
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hsq : r^2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have h40 : 4/d ≤ r := Real.le_sqrt_of_sq_le hcut
  have hs : 4 ≤ d*r := by
    simpa only [mul_comm] using (div_le_iff₀ hd).1 h40
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hL : Real.log (n : ℝ) ≤ 2*(r-1) := by
    rw [← hsq, Real.log_pow]
    norm_num
    linarith only [hlog]
  calc
    _ ≤ 4*r := by linarith only [hL]
    _ ≤ (d*r)*r := mul_le_mul_of_nonneg_right hs hr0.le
    _ = _ := by rw [mul_assoc, ← pow_two, hsq]

theorem minkowski_totally_real_exp_two : target_pred (Real.exp 2) := by
  refine ⟨Real.one_lt_exp_iff.2 (by norm_num), ?_⟩
  intro ε hε
  let d := ε / Real.exp 2
  have hd : 0 < d := div_pos hε (Real.exp_pos _)
  refine ⟨max 2 ⌈(4/d)^2⌉₊, le_max_left _ _, ?_⟩
  intro K _ _ hN hReal
  let n := Module.finrank ℚ K
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from (by decide : 1 ≤ 2).trans ((le_max_left _ _).trans hN))
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hF : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have ht := NumberField.abs_discr_ge' K
  rw [hReal] at ht
  have htR : (n : ℝ)^(2*n) / (n.factorial : ℝ)^2 ≤ ((NumberField.discr K).natAbs : ℝ) := by
    have hab : ((|NumberField.discr K| : ℤ) : ℝ) = ((NumberField.discr K).natAbs : ℝ) := by
      rw [← Int.natCast_natAbs]
      norm_num
    simpa only [n,mul_zero,pow_zero,one_mul,hab] using ht
  have hp := Real.rpow_le_rpow (by positivity) htR (inv_nonneg.mpr hn0.le)
  have hS := Real.sum_log_le hn1
  rw [Real.sum_log_eq_log_factorial, Nat.floor_natCast] at hS
  have hnNat : 1 ≤ n := by exact_mod_cast hn1
  have hcut : (4/d)^2 ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hB := logBudget n hnNat d hd hcut
  have hlogs : (2-d : ℝ) ≤
      Real.log ((n : ℝ)^(2*n)/(n.factorial : ℝ)^2)*(n : ℝ)⁻¹ := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,← div_eq_mul_inv]
    apply (le_div_iff₀ hn0).2
    push_cast
    linarith only [hS,hB]
  have hE := Real.exp_le_exp.2 hlogs
  rw [← Real.rpow_def_of_pos (by positivity)] at hE
  have hcancel : Real.exp 2 * d = ε := by
    dsimp [d]
    field_simp [Real.exp_ne_zero]
  have hslack : Real.exp 2 - ε ≤ Real.exp (2-d) := by
    calc
      _ = Real.exp 2 * (1-d) := by rw [mul_sub, mul_one, hcancel]
      _ ≤ Real.exp 2 * Real.exp (-d) :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-d))
          (Real.exp_pos _).le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]
  exact hslack.trans (hE.trans hp)

set_option maxHeartbeats 1600000 in
private theorem exp_two_lower : (738905609893065022723042746057500781/100000000000000000000000000000000000 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 56
  simp_rw [Finset.sum_range_succ] at h
  exact le_trans (by norm_num) h

theorem target_bound : target_pred (738905609893065022723042746057500781/100000000000000000000000000000000000) := by
  refine ⟨by norm_num, ?_⟩
  intro ε hε
  obtain ⟨N0,hN,h⟩ := minkowski_totally_real_exp_two.2 ε hε
  refine ⟨N0,hN,?_⟩
  intro K _ _ hk hr
  exact (sub_le_sub_right exp_two_lower ε).trans (h K hk hr)

end SharpBounds

#print axioms SharpBounds.minkowski_totally_real_exp_two
#print axioms SharpBounds.target_bound
