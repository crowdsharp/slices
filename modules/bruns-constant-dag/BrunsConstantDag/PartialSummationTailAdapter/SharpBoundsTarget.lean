import BrunsConstantDag.Specs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open BrunsConstantDag.Specs

namespace BrunsConstantDag.PartialSummationTailAdapter

private noncomputable def indicator (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ Nat.Prime (p + 2) then 1 else 0

private theorem weight_nonneg (p : ℕ) : 0 ≤ twinWeight p := by
  unfold twinWeight
  split <;> positivity

private theorem weight_le (p : ℕ) : twinWeight p ≤ 2 * (indicator p / (p : ℝ)) := by
  simp only [twinWeight, indicator]
  split
  · rename_i hp
    have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
    have h : 1 / ((p + 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.le_add_right p 2)
    linarith
  · simp

private theorem log_at_least_one {q : ℕ} (hq : 4 ≤ q) : 1 ≤ Real.log (q : ℝ) := by
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h2
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hq))

private theorem log_recip_step (q : ℕ) (hq : 16 ≤ q) :
    1 / ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) ≤
      1 / Real.log (((q - 1 : ℕ) : ℝ)) - 1 / Real.log (q : ℝ) := by
  let x : ℝ := q
  let y : ℝ := ((q - 1 : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < q by omega)
  have hy : 0 < y := by dsimp [y]; exact_mod_cast (show 0 < q - 1 by omega)
  have hxy : y + 1 = x := by
    dsimp [x, y]
    exact_mod_cast (show q - 1 + 1 = q by omega)
  have hlogy : 0 < Real.log y := by
    exact zero_lt_one.trans_le (log_at_least_one (show 4 ≤ q - 1 by omega))
  have hlogs : Real.log y ≤ Real.log x := Real.log_le_log hy (by linarith)
  have hlogx : 0 < Real.log x := hlogy.trans_le hlogs
  have hdiff : 1 / x ≤ Real.log x - Real.log y := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    convert h using 1
    rw [inv_div]
    field_simp [hx.ne']
    linarith
  change 1 / (x * Real.log x ^ 2) ≤ 1 / Real.log y - 1 / Real.log x
  calc
    _ = (1 / x) / (Real.log x ^ 2) := by field_simp
    _ ≤ (Real.log x - Real.log y) / (Real.log x ^ 2) :=
      div_le_div_of_nonneg_right hdiff (sq_nonneg _)
    _ ≤ (Real.log x - Real.log y) / (Real.log y * Real.log x) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hlogs) (mul_pos hlogy hlogx)
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hlogs hlogx.le)
    _ = _ := by field_simp

theorem partial_summation_tail_ok : PartialSummationTailAdapterSpec := by
  classical
  constructor
  · intro L U hL hU
    have hs := summable_of_sum_range_le weight_nonneg hU
    obtain ⟨M, hM⟩ := hL
    exact ⟨hs, hM.trans (hs.sum_le_tsum _ (fun p _ => weight_nonneg p)),
      Real.tsum_le_of_sum_range_le weight_nonneg hU⟩
  · intro M C U hM hC hcount hBudget N
    let initial := ∑ p ∈ Finset.range M, twinWeight p
    let A (q : ℕ) : ℝ := ∑ p ∈ Finset.Icc M q, indicator p
    let T (q : ℕ) : ℝ := ∑ p ∈ Finset.Icc M q, indicator p / (p : ℝ)
    let F (q : ℕ) : ℝ := 1 / Real.log (q : ℝ)
    have hA (q : ℕ) (hq : M ≤ q) : A q ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2 := by
      simpa only [A, indicator, Finset.sum_boole, twinCountIn] using hcount q hq
    have hbound (q : ℕ) (hq : M ≤ q) :
        T q ≤ A q / (q : ℝ) + C * (F (M - 1) - F (q - 1)) := by
      induction q, hq using Nat.le_induction with
      | base =>
        simp [T, A]
      | succ q hq ih =>
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have hqstep : (0 : ℝ) < (q : ℝ) + 1 := by linarith
        have hRatio : A q / (q : ℝ) ≤ C / Real.log (q : ℝ) ^ 2 := by
          apply (div_le_iff₀ hqpos).2
          convert hA q hq using 1
          ring
        have hShift : A q / (q : ℝ) - A q / ((q : ℝ) + 1) ≤
            C * (F (q - 1) - F q) := by
          calc
            _ = (A q / (q : ℝ)) / ((q : ℝ) + 1) := by field_simp; ring
            _ ≤ (C / Real.log (q : ℝ) ^ 2) / ((q : ℝ) + 1) :=
              div_le_div_of_nonneg_right hRatio hqstep.le
            _ ≤ (C / Real.log (q : ℝ) ^ 2) / (q : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hqpos (by linarith)
            _ = C * (1 / ((q : ℝ) * Real.log (q : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (log_recip_step q (by omega)) hC.le
        have ha : A (q + 1) = A q + indicator (q + 1) := by
          exact Finset.sum_Icc_succ_top (by omega) _
        have ht : T (q + 1) = T q + indicator (q + 1) / ((q + 1 : ℕ) : ℝ) := by
          exact Finset.sum_Icc_succ_top (by omega) _
        rw [ha, ht, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_div]
        linarith
    have hPartial (q : ℕ) (hq : M ≤ q) :
        (∑ p ∈ Finset.range (q + 1), twinWeight p) ≤ initial + 2 * T q := by
      induction q, hq using Nat.le_induction with
      | base =>
        rw [Finset.sum_range_succ]
        simpa [T, initial] using add_le_add_left (weight_le M) initial
      | succ q hq ih =>
        have ht : T (q + 1) = T q + indicator (q + 1) / ((q + 1 : ℕ) : ℝ) :=
          Finset.sum_Icc_succ_top (by omega) _
        rw [Finset.sum_range_succ, ht]
        linarith [weight_le (q + 1)]
    by_cases hN : N ≤ M
    · have hpre : (∑ p ∈ Finset.range N, twinWeight p) ≤ initial :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun p _ _ => weight_nonneg p)
      have hp : 0 ≤ (2 * C) / Real.log (((M - 1 : ℕ) : ℝ)) := by
        have := log_at_least_one (show 4 ≤ M - 1 by omega)
        positivity
      linarith
    · obtain ⟨q, rfl⟩ : ∃ q, N = q + 1 := ⟨N - 1, by omega⟩
      have hq : M ≤ q := by omega
      have hlog : 1 ≤ Real.log (q : ℝ) := log_at_least_one (by omega)
      have hlogPrev : 1 ≤ Real.log (((q - 1 : ℕ) : ℝ)) := log_at_least_one (by omega)
      have hlogs : Real.log (((q - 1 : ℕ) : ℝ)) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < q - 1 by omega))
          (by exact_mod_cast Nat.sub_le q 1)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hcoeff : A q / (q : ℝ) ≤ C * F (q - 1) := by
        calc
          _ ≤ C / Real.log (q : ℝ) ^ 2 := by
            apply (div_le_iff₀ hqpos).2
            convert hA q hq using 1
            ring
          _ ≤ C / Real.log (((q - 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left hC.le (by linarith) (by nlinarith)
          _ = _ := by simp [F, div_eq_mul_inv]
      have hTail : T q ≤ C * F (M - 1) := by linarith [hbound q hq]
      have hBudget' : initial + 2 * (C * F (M - 1)) ≤ U := by
        simpa only [initial, F, mul_one_div, mul_div_assoc] using hBudget
      linarith [hPartial q hq]

#print axioms partial_summation_tail_ok

end BrunsConstantDag.PartialSummationTailAdapter
