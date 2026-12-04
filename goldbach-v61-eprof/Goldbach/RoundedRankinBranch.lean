import Goldbach.GridValueRefinement

/-! The source's negative-exponent Rankin branch, including its directed
rounding. The large ordinary bound on U is explicit; no exponential evaluator
guard is assumed. The separate final `max 1` floor is not asserted here. -/
namespace Goldbach
namespace RankinSeries
namespace RoundedBranch
open FixedPoint Evaluation

def exponentHi (A U : Interval) (c : ℤ) : ℤ :=
  (sub (point c) (mulCode (10^15) A U)).hi

def candidate (A U : Interval) (c : ℤ) : ℤ :=
  if exponentHi A U c < 0 then
    10^15-(Corner.expValue (point (exponentHi A U c))).hi
  else 0

def update (A U : Interval) (c base : ℤ) : ℤ :=
  if exponentHi A U c < 0 then
    max base (10^15-(Corner.expValue (point (exponentHi A U c))).hi)
  else base

theorem update_eq_max_candidate (A U : Interval) (c : ℤ) {base : ℤ} (hb : 0 ≤ base) :
    update A U c base = max base (candidate A U c) := by
  by_cases he : exponentHi A U c < 0
  · simp only [update,candidate,if_pos he]
  · simp only [update,candidate,if_neg he,max_eq_left hb]

def guardedFold (A : ℕ → Interval) (c : ℕ → ℤ) (U : Interval) (base : ℤ) : ℕ → ℤ
  | 0 => base
  | n+1 => update (A n) U (c n) (guardedFold A c U base n)

theorem guardedFold_eq_raise (A : ℕ → Interval) (c : ℕ → ℤ) (U : Interval)
    {base : ℤ} (hb : 0 ≤ base) (n : ℕ) :
    guardedFold A c U base n = Corner.raiseCorners (fun i => candidate (A i) U (c i)) base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [guardedFold,ih,update_eq_max_candidate _ _ _ (hb.trans (Corner.base_le_raiseCorners _ _ n))]
    rfl

/-- The source's final floor requires its own certified positive baseline. -/
theorem clamp_bound {best : ℤ} {v : ℝ}
    (hfloor : 1/(10^15 : ℝ) ≤ v) (hbest : (best : ℝ)/(10^15 : ℝ) ≤ v) :
    ((min (10^15) (max 1 best) : ℤ) : ℝ)/(10^15 : ℝ) ≤ v := by
  have hm : ((max 1 best : ℤ) : ℝ)/(10^15 : ℝ) ≤ v := by
    rcases le_total (1 : ℤ) best with h | h
    · rw [max_eq_right h]
      exact hbest
    · rw [max_eq_left h]
      simpa only [Int.cast_one] using hfloor
  apply le_trans _ hm
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Int.cast_le.mpr (min_le_right _ _)

theorem exponentHi_upper {A U : Interval} {α u : ℝ} (c : ℤ)
    (hA : Contains (10^15) A α) (hU : Contains (10^15) U u) :
    (c : ℝ)/(10^15 : ℝ)-α*u ≤ (exponentHi A U c : ℝ)/(10^15 : ℝ) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have h := (contains_bounds hs (sub_sound (point_sound hs c) (mulCode_sound hs hA hU))).2
  simpa only [exponentHi,Int.cast_pow,Int.cast_ofNat] using h

theorem exponentHi_lower {A U : Interval} {c : ℤ}
    (hAo : A.lo ≤ A.hi) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hUo : U.lo ≤ U.hi) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hc : 0 ≤ c) : -(4*10^30) ≤ exponentHi A U c := by
  have hp : A.lo*U.lo ≤ (4*10^15)*(10^30) :=
    (mul_le_mul_of_nonneg_right (hAo.trans hAhi) hUlo).trans
      (mul_le_mul_of_nonneg_left (hUo.trans hUhi) (by norm_num))
  have hf := Int.ediv_mul_le (A.lo*U.lo) (by norm_num : (10^15 : ℤ) ≠ 0)
  have hb : A.lo*U.lo/(10^15) ≤ 4*10^30 := by nlinarith
  simp only [exponentHi,sub,point,mulCode,hAlo,hUlo,and_self,if_true]
  omega

theorem exponentHi_bounds {A U : Interval} {c : ℤ}
    (hAo : A.lo ≤ A.hi) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hUo : U.lo ≤ U.hi) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hc : 0 ≤ c) (he : exponentHi A U c < 0) :
    Corner.ExpBounds (point (exponentHi A U c)) := by
  have hl := exponentHi_lower hAo hAlo hAhi hUo hUlo hUhi hc
  have hb : |exponentHi A U c| ≤ (10^31 : ℤ) := by
    rw [abs_of_neg he]
    norm_num at hl ⊢
    omega
  exact ⟨hb,hb⟩

theorem candidate_bound {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {A U : Interval} {c : ℤ} {q α u W : ℝ}
    (hq : 1 < q) (hW : q^u ≤ W)
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hC : LogDP.rankinLog P (α/Real.log q) ≤ (c : ℝ)/(10^15 : ℝ)) :
    (candidate A U c : ℝ)/(10^15 : ℝ) ≤ LogDP.normalizedJ P W := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hα := (input_range_of_assertions hA hAlo hAhi).1
  have hcR := (LogDP.rankinLog_nonneg hP (div_nonneg hα (Real.log_pos hq).le)).trans hC
  have hc : 0 ≤ c := by
    have : (0 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  unfold candidate
  split_ifs with he
  · have hb := exponentHi_bounds (contains_ordered hA) hAlo hAhi
      (contains_ordered hU) hUlo hUhi hc he
    have hx := (contains_bounds hs
      (Corner.expValue_sound (point_sound hs (exponentHi A U c)) hb)).2
    have hr := LogDP.rounded_rankin_candidate (H := (Corner.expValue (point (exponentHi A U c))).hi)
      hP hq hα hW hC (exponentHi_upper c hA hU) hs
      (by simpa only [Int.cast_pow,Int.cast_ofNat] using hx)
    simpa only [Int.cast_pow,Int.cast_ofNat] using hr
  · simpa using (LogDP.normalizedJ_bounds hP W).1

theorem candidate_inverse {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {A U : Interval} {c : ℤ} {q α u W : ℝ}
    (hq : 1 < q) (hW : q^u ≤ W)
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hUhi : U.hi ≤ 10^30)
    (hC : LogDP.rankinLog P (α/Real.log q) ≤ (c : ℝ)/(10^15 : ℝ))
    (hpos : 0 < candidate A U c) :
    0 < LogDP.normalizedJ P W ∧
      1/LogDP.normalizedJ P W ≤ (10^15 : ℝ)/(candidate A U c : ℝ) := by
  have h := candidate_bound hP hq hW hA hAlo hAhi hU hUlo hUhi hC
  have hp : (0 : ℝ) < (candidate A U c : ℝ)/(10^15 : ℝ) :=
    div_pos (by exact_mod_cast hpos) (by norm_num)
  exact ⟨hp.trans_le h,by simpa only [one_div_div] using one_div_le_one_div_of_le hp h⟩

end RoundedBranch
end RankinSeries
end Goldbach
