import DirichletDivisorDag.Specs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace DirichletDivisorDag.QuarterPlusEpsilonClassicalDirichletEliminator


private theorem cast_div_floor_error (N i : ℕ) (hi : 0 < i) :
    (N : ℝ) / i - 1 ≤ ((N / i : ℕ) : ℝ) := by
  have h : N < (N / i + 1) * i :=
    (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self _)
  have h' : (N : ℝ) < (((N / i : ℕ) : ℝ) + 1) * i := by exact_mod_cast h
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hd := (div_lt_iff₀ hi').mpr h'
  linarith

private theorem log_succ_sub_log (m : ℕ) (hm : 0 < m) :
    Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.log_div (by positivity) hmp.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < m + 1) hmp)
  simpa only [add_div, div_self hmp.ne', add_sub_cancel_left] using h

private theorem main_term_error (N m : ℕ) (hm : 1 ≤ m) (hL : m ^ 2 ≤ N)
    (hU : N < (m + 1) ^ 2) :
    |2 * (N : ℝ) * (harmonic m : ℝ) - (N : ℝ) * Real.log (N : ℝ) -
      2 * Real.eulerMascheroniConstant * (N : ℝ)| ≤ 8 * (m : ℝ) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL' : ((m : ℝ) ^ 2) ≤ N := by exact_mod_cast hL
  have hU' : (N : ℝ) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hU
  have hlogL := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) ^ 2) hL'
  have hlogU := Real.log_le_log (lt_of_lt_of_le (by positivity : (0 : ℝ) < (m : ℝ) ^ 2) hL') hU'.le
  rw [Real.log_pow] at hlogL hlogU
  norm_num at hlogL hlogU
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  rw [Real.eulerMascheroniSeq] at hl
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega : m ≠ 0)] at hu
  have hstep := log_succ_sub_log m (by omega)
  have hminus : -(2 * (1 / (m : ℝ))) ≤
      2 * ((harmonic m : ℝ) - Real.eulerMascheroniConstant) - Real.log (N : ℝ) := by
    linarith only [hl, hu, hlogL, hlogU, hstep]
  have hplus : 2 * ((harmonic m : ℝ) - Real.eulerMascheroniConstant) - Real.log (N : ℝ) ≤
      2 * (1 / (m : ℝ)) := by
    linarith only [hl, hu, hlogL, hlogU, hstep]
  have h4 : (N : ℝ) / m ≤ 4 * (m : ℝ) := by
    apply (div_le_iff₀ hm₀).2
    calc
      (N : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := hU'.le
      _ ≤ (2 * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hl' := mul_le_mul_of_nonneg_left hminus hN
  have hu' := mul_le_mul_of_nonneg_left hplus hN
  rw [abs_le]
  have hScale : (N : ℝ) * (2 * (1 / (m : ℝ))) = 2 * ((N : ℝ) / m) := by ring
  constructor <;> nlinarith only [hl', hu', hScale, h4]

theorem quarter_plus_eps_dirichlet_ok : DirichletDivisorDag.Specs.QuarterPlusEpsilonClassicalDirichletEliminatorSpec := by
  intro hyperbola
  refine ⟨13, by norm_num, fun ε hε N hN => ?_⟩
  let m := N.sqrt
  have hm : 1 ≤ m := Nat.le_sqrt'.2 (by simpa using (show 1 ≤ N by omega))
  have hL : m ^ 2 ≤ N := Nat.sqrt_le' N
  have hU : N < (m + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL' : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast hL
  have hU' : (N : ℝ) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hU
  have hGap : (N : ℝ) - (m : ℝ) ^ 2 ≤ 3 * (m : ℝ) := by nlinarith
  have hSum :
      (∑ i ∈ Finset.Icc 1 m, (N : ℝ) / i) = (N : ℝ) * (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  have hFloorLow :
      (N : ℝ) * (harmonic m : ℝ) - m ≤ ∑ i ∈ Finset.Icc 1 m, ((N / i : ℕ) : ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.Icc 1 m) (f := fun i : ℕ => (N : ℝ) / i - 1)
      (g := fun i : ℕ => ((N / i : ℕ) : ℝ)) (fun i hi =>
        cast_div_floor_error N i (Finset.mem_Icc.mp hi).1)
    simpa [Finset.sum_sub_distrib, hSum] using h
  have hFloorUp :
      (∑ i ∈ Finset.Icc 1 m, ((N / i : ℕ) : ℝ)) ≤ (N : ℝ) * (harmonic m : ℝ) := by
    rw [← hSum]
    exact Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
  have hH : (Specs.divisorSumNat N : ℝ) + (m : ℝ) ^ 2 =
      2 * ∑ i ∈ Finset.Icc 1 m, ((N / i : ℕ) : ℝ) := by
    exact_mod_cast hyperbola N (by omega)
  have hMain := abs_le.mp (main_term_error N m hm hL hU)
  have hAbs :
      |(Specs.divisorSumNat N : ℝ) - (N : ℝ) * Real.log (N : ℝ) -
        (2 * Real.eulerMascheroniConstant - 1) * (N : ℝ)| ≤ 13 * (m : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith only [hMain.1, hMain.2, hFloorLow, hFloorUp, hH, hGap, hL']
  have hsqrt : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith [Real.sqrt_nonneg (N : ℝ), sq_nonneg ((m : ℝ) - Real.sqrt (N : ℝ))]
  apply hAbs.trans
  gcongr
  rw [Real.sqrt_eq_rpow] at hsqrt
  exact hsqrt.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith))

end DirichletDivisorDag.QuarterPlusEpsilonClassicalDirichletEliminator
