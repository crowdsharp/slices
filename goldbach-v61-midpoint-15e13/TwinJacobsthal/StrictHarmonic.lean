import TwinJacobsthal.SixWheelCutoffChecks
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

/-- The ordinary harmonic sum with the manuscript's strict real cutoff. -/
def strictHarmonic (x : ℝ) : ℝ := ∑ n∈contourBelow x,(n:ℝ)⁻¹

theorem strictHarmonic_eq_sum_range (x : ℝ) :
    strictHarmonic x=∑ n∈Finset.range ⌈x⌉₊,(n:ℝ)⁻¹ := by
  rw [strictHarmonic,contourBelow,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n; simp
  · rw [if_pos (Nat.pos_of_ne_zero hn)]

theorem strictHarmonic_eq_harmonic (x : ℝ) :
    strictHarmonic x=(harmonic (⌈x⌉₊-1):ℝ) := by
  rw [strictHarmonic_eq_sum_range]
  cases h : ⌈x⌉₊ with
  | zero => simp [harmonic_zero]
  | succ N =>
    simp [Finset.sum_range_succ',harmonic,Rat.cast_sum,Rat.cast_inv]

theorem strictHarmonic_eq_zero_of_le_one {x : ℝ} (hx : x≤1) :
    strictHarmonic x=0 := by
  simp [strictHarmonic,contourBelow_eq_empty hx]

theorem strictHarmonic_nonneg (x : ℝ) : 0≤strictHarmonic x := by
  unfold strictHarmonic
  exact Finset.sum_nonneg (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))

theorem strictHarmonic_mono : Monotone strictHarmonic := by
  intro x y hxy
  unfold strictHarmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (contourBelow_mono hxy)
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))

theorem strictHarmonic_ceil_recurrence {x : ℝ} (hx : 0<x) :
    strictHarmonic x=(harmonic ⌈x⌉₊:ℝ)-(⌈x⌉₊:ℝ)⁻¹ := by
  have hn : 0<⌈x⌉₊ := Nat.ceil_pos.mpr hx
  rw [strictHarmonic_eq_harmonic]
  have he : ⌈x⌉₊-1+1=⌈x⌉₊ := by omega
  have hh := harmonic_succ (⌈x⌉₊-1)
  rw [he] at hh
  have hc := congrArg (fun q : ℚ => (q:ℝ)) hh
  push_cast at hc
  linarith

/-- The Euler constant brackets the strict cutoff sum at the adjacent ceiling. -/
theorem strictHarmonic_ceil_bracket {x : ℝ} (hx : 0<x) :
    Real.log (⌈x⌉₊:ℝ)-(⌈x⌉₊:ℝ)⁻¹+Real.eulerMascheroniConstant<strictHarmonic x ∧
      strictHarmonic x<Real.log (⌈x⌉₊:ℝ)+Real.eulerMascheroniConstant := by
  have hn : 0<⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hlo := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' ⌈x⌉₊
  have hhi := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (⌈x⌉₊-1)
  simp only [Real.eulerMascheroniSeq',Nat.ne_of_gt hn,if_false] at hlo
  have he : ((⌈x⌉₊-1:ℕ):ℝ)+1=(⌈x⌉₊:ℝ) := by
    exact_mod_cast (show ⌈x⌉₊-1+1=⌈x⌉₊ by omega)
  rw [Real.eulerMascheroniSeq,he,← strictHarmonic_eq_harmonic] at hhi
  constructor
  · rw [strictHarmonic_ceil_recurrence hx]; linarith
  · linarith

/-- Uniform reciprocal error, valid even below the first positive integer. -/
theorem strictHarmonic_log_error_lt {x : ℝ} (hx : 0<x) :
    |strictHarmonic x-Real.log x-Real.eulerMascheroniConstant|<1/x := by
  obtain ⟨hlo,hhi⟩ := strictHarmonic_ceil_bracket hx
  have hn : (0:ℝ)<⌈x⌉₊ := lt_of_lt_of_le hx (Nat.le_ceil x)
  have hlog := Real.log_le_log hx (Nat.le_ceil x)
  have hinv := one_div_le_one_div_of_le hx (Nat.le_ceil x)
  have hquot := Real.log_le_sub_one_of_pos (div_pos hn hx)
  rw [Real.log_div hn.ne' hx.ne'] at hquot
  have hceil := Nat.ceil_lt_add_one hx.le
  have hdiv := (div_lt_div_iff_of_pos_right hx).mpr hceil
  rw [add_div,div_self hx.ne'] at hdiv
  rw [abs_lt]
  constructor <;> simp only [one_div] at * <;> linarith

theorem strictHarmonic_log_error {x : ℝ} (hx : 0<x) :
    |strictHarmonic x-Real.log x-Real.eulerMascheroniConstant|≤1/x :=
  (strictHarmonic_log_error_lt hx).le

end
end TwinJacobsthal
