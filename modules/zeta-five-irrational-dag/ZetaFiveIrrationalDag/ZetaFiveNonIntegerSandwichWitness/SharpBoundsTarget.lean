import ZetaFiveIrrationalDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ZetaFiveIrrationalDag.ZetaFiveNonIntegerSandwichWitness

open scoped BigOperators

theorem zeta5_non_integer_ok : Specs.ZetaFiveNonIntegerSandwichWitnessSpec := by
  let f (n : ℕ) : ℝ := 1 / (((n+1 : ℕ) : ℝ)^5)
  let g (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have f_nonneg (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have g_nonneg (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have term_le (n : ℕ) : f (n+1) ≤ (1/16)*(g n-g (n+1)) := by
    let t : ℝ := (n : ℝ)+1
    have ht : 1 ≤ t := by dsimp [t]; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hquad : 4*t ≤ (t+1)^2 := by nlinarith only [sq_nonneg (t-1)]
    have hfour : 4 ≤ (t+1)^2 := by nlinarith only [ht, sq_nonneg (t-1)]
    have hpair := mul_le_mul hquad hfour (by norm_num : (0:ℝ) ≤ 4)
      (show 0 ≤ (t+1)^2 from sq_nonneg _)
    have hpow : 16*t*(t+1) ≤ (t+1)^5 := by
      nlinarith only [mul_le_mul_of_nonneg_right hpair (by linarith only [ht] : 0 ≤ t+1)]
    have ht0 : t ≠ 0 := by linarith only [ht]
    have ht1 : t+1 ≠ 0 := by linarith only [ht]
    calc
      f (n+1) = 1/(t+1)^5 := by simp [f,t,Nat.cast_add]
      _ ≤ 1/(16*t*(t+1)) := one_div_le_one_div_of_le (by
        exact mul_pos (mul_pos (by norm_num) (by linarith only [ht])) (by linarith only [ht])) hpow
      _ = (1/16)*(g n-g (n+1)) := by
        have hgn : g n = 1/t := rfl
        have hgs : g (n+1) = 1/(t+1) := by simp [g,t,Nat.cast_add]
        rw [hgn,hgs]
        field_simp [ht0,ht1]
        <;> ring
  have telescope (N : ℕ) :
      (∑ n ∈ Finset.range N, (g n-g (n+1))) = g 0-g N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, f n) ≤ 1 + 1/16 := by
    cases N with
    | zero => norm_num
    | succ N =>
      rw [Finset.sum_range_succ']
      have h := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => term_le n)
      rw [← Finset.mul_sum,telescope] at h
      have hf0 : f 0 = 1 := by norm_num [f]
      have hg0 : g 0 = 1 := by norm_num [g]
      rw [hg0] at h
      rw [hf0]
      linarith only [h,g_nonneg N]
  have hf := summable_of_sum_range_le f_nonneg hsum
  have hlo : (33 / 32 : ℝ) ≤ ∑' n, f n := by
    calc
      _ = ∑ n ∈ Finset.range 2, f n := by norm_num [f,Finset.sum_range_succ]
      _ ≤ ∑' n, f n := hf.sum_le_tsum (Finset.range 2) (fun n _ => f_nonneg n)
  have hhi := Real.tsum_le_of_sum_range_le f_nonneg hsum
  change 1 < (∑' n, f n) ∧ (∑' n, f n) < (35/32 : ℝ)
  exact ⟨by linarith only [hlo],by linarith only [hhi]⟩

#print axioms zeta5_non_integer_ok
end ZetaFiveIrrationalDag.ZetaFiveNonIntegerSandwichWitness
