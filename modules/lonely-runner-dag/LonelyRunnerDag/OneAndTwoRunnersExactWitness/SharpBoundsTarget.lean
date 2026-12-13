import LonelyRunnerDag.Specs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace LonelyRunnerDag.OneAndTwoRunnersExactWitness

private theorem interval_distance (x δ : ℝ) (m : ℤ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
    δ ≤ |x-(m:ℝ)| := by
  by_cases hm : m ≤ 0
  · have h : (m:ℝ) ≤ 0 := by exact_mod_cast hm
    exact le_trans (by linarith : δ ≤ x-(m:ℝ)) (le_abs_self _)
  · have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact le_trans (by linarith : δ ≤ -(x-(m:ℝ))) (neg_le_abs _)

private theorem two_speeds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ∃ t : ℝ, 0 < t ∧ (∀ m : ℤ, (1:ℝ)/3 ≤ |t*a-(m:ℝ)|) ∧
      (∀ m : ℤ, (1:ℝ)/3 ≤ |t*b-(m:ℝ)|) := by
  have hd : 0 < a+b := by linarith
  have hN : ∃ n : ℤ, 0 < (n:ℝ) ∧ (1:ℝ)/3 ≤ (n:ℝ)*a/(a+b) ∧ (n:ℝ)*a/(a+b) ≤ 2/3 := by
    by_cases h : b ≤ 2*a
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · apply (le_div_iff₀ hd).mpr
        push_cast
        linarith
      · apply (div_le_iff₀ hd).mpr
        push_cast
        linarith
    · let x := (a+b)/(3*a)
      let n := ⌈x⌉
      have hx : 0 < x := div_pos hd (by linarith)
      have hlow : x ≤ (n:ℝ) := Int.le_ceil x
      have hhigh : (n:ℝ) < x+1 := Int.ceil_lt_add_one x
      have h₀ : x*(3*a)=a+b := div_mul_cancel₀ _ (by linarith)
      refine ⟨n,hx.trans_le hlow,?_ ,?_⟩
      · apply (le_div_iff₀ hd).mpr
        have H := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 3*a by linarith)
        rw [h₀] at H
        nlinarith only [H]
      · apply (div_le_iff₀ hd).mpr
        have H := mul_lt_mul_of_pos_right hhigh (show 0 < 3*a by linarith)
        rw [add_mul, h₀, one_mul] at H
        nlinarith only [H, h]
  obtain ⟨n,hn,hl,hu⟩ := hN
  let t := (n:ℝ)/(a+b)
  have ht : 0 < t := div_pos hn hd
  have hta : t*a = (n:ℝ)*a/(a+b) := by dsimp [t]; ring
  have htSum : t*a+t*b = (n:ℝ) := by
    rw [← mul_add]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨t,ht, ?_, ?_⟩
  · intro m
    rw [hta]
    exact interval_distance _ _ m hl (by linarith)
  · intro m
    have H := interval_distance (t*a) (1/3) (n-m) (hta.symm ▸ hl) (by rw [hta]; linarith)
    push_cast at H
    have he : t*b-(m:ℝ) = -(t*a-((n:ℝ)-(m:ℝ))) := by linarith
    rw [he, abs_neg]
    exact H

theorem one_two_runners_exact_ok : LonelyRunnerDag.Specs.OneAndTwoRunnersExactWitnessSpec := by
  intro k v h₁ h₂ hv _
  interval_cases k
  · have hp : (0 : ℝ) < v 0 := by exact_mod_cast (show 0 < v 0 from hv 0)
    refine ⟨(1/2)/(v 0:ℝ), div_pos (by norm_num) hp, ?_⟩
    intro j m
    have e : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    rw [div_mul_cancel₀ _ hp.ne']
    norm_num
    exact interval_distance (1/2) (1/2) m (by norm_num) (by norm_num)
  · have ha : (0 : ℝ) < v 0 := by exact_mod_cast (show 0 < v 0 from hv 0)
    have hb : (0 : ℝ) < v 1 := by exact_mod_cast (show 0 < v 1 from hv 1)
    rcases le_total (v 0 : ℝ) (v 1 : ℝ) with h | h
    · obtain ⟨t,ht,hA,hB⟩ := two_speeds (v 0) (v 1) ha hb h
      refine ⟨t,ht,?_⟩
      intro j m
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hA m
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hB m
    · obtain ⟨t,ht,hB,hA⟩ := two_speeds (v 1) (v 0) hb ha h
      refine ⟨t,ht,?_⟩
      intro j m
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hA m
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hB m

end LonelyRunnerDag.OneAndTwoRunnersExactWitness
