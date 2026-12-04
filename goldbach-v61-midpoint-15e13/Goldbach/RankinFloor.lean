import Goldbach.OddDensityBaseline

/-! The Rankin stage's outer gate, initialized baseline and final clamp.
This stage does not include the separate inclusion-exclusion update. -/
namespace Goldbach
namespace RankinSeries
namespace RoundedBranch
open FixedPoint Evaluation GridValues

def rankinStage (Q U : Interval) (base : ℤ) : ℤ :=
  if 2*10^15 < U.lo then gridBest Q U base else base

def clampedRankin (Q U : Interval) (base : ℤ) : ℤ :=
  min (10^15) (max 1 (rankinStage Q U base))

theorem rankinStage_eq_guarded (Q U : Interval) {base : ℤ} (hb : 0 ≤ base) :
    rankinStage Q U base =
      if 2*10^15 < U.lo then
        guardedFold alphaInput (fun i => precomputeFromNumerals i Q) U base 16
      else base := by
  simp only [rankinStage,gridBest,gridCandidate,guardedFold_eq_raise _ _ _ hb]

theorem guardedFold_congr_coeff (A : ℕ → Interval) (U : Interval) (c d : ℕ → ℤ)
    (base : ℤ) (n : ℕ) (hcd : ∀ i < n, c i = d i) :
    guardedFold A c U base n = guardedFold A d U base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [guardedFold,guardedFold,ih (fun i hi => hcd i (Nat.lt_succ_of_lt hi)),hcd n (Nat.lt_succ_self n)]

theorem rankinStage_eq_original_precompute (Q U : Interval) {base : ℤ} (hb : 0 ≤ base) :
    rankinStage Q U base =
      if 2*10^15 < U.lo then
        guardedFold alphaInput (fun i => Corner.precomputeUnits (alphaInput i) Q) U base 16
      else base := by
  rw [rankinStage_eq_guarded Q U hb]
  rw [guardedFold_congr_coeff alphaInput U _ _ base 16
    (fun i hi => precomputeFromNumerals_eq hi Q)]

theorem base_le_rankinStage (Q U : Interval) (base : ℤ) : base ≤ rankinStage Q U base := by
  unfold rankinStage
  split_ifs
  · exact Corner.base_le_raiseCorners _ _ _
  · exact le_rfl

theorem clampedRankin_range (Q U : Interval) (base : ℤ) :
    1 ≤ clampedRankin Q U base ∧ clampedRankin Q U base ≤ 10^15 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem rankinStage_bound {Q U : Interval} {base : ℤ} {v : ℝ}
    (hb : (base : ℝ)/(10^15 : ℝ) ≤ v)
    (hf : ∀ i < 16, (gridCandidate i Q U : ℝ)/(10^15 : ℝ) ≤ v) :
    (rankinStage Q U base : ℝ)/(10^15 : ℝ) ≤ v := by
  unfold rankinStage
  split_ifs
  · exact raiseCandidates_bound _ hb hf
  · exact hb

theorem clampedRankin_bound {Q U : Interval} {base : ℤ} {v : ℝ}
    (hfloor : 1/(10^15 : ℝ) ≤ v) (hb : (base : ℝ)/(10^15 : ℝ) ≤ v)
    (hf : ∀ i < 16, (gridCandidate i Q U : ℝ)/(10^15 : ℝ) ≤ v) :
    (clampedRankin Q U base : ℝ)/(10^15 : ℝ) ≤ v :=
  clamp_bound hfloor (rankinStage_bound hb hf)

theorem one_unit_of_positive_integer_lower {c : ℤ} {v : ℝ} (hc : 0 < c)
    (hv : (c : ℝ)/(10^15 : ℝ) ≤ v) : 1/(10^15 : ℝ) ≤ v := by
  apply le_trans _ hv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show (1 : ℤ) ≤ c by omega)

theorem gridBest_pos_of_entry {Q U : Interval} {i : ℕ} (hi : i < 16)
    (hp : 0 < gridCandidate i Q U) : 0 < gridBest Q U 0 :=
  hp.trans_le (Corner.term_le_raiseCorners _ _ hi)

theorem one_unit_of_positive_grid {Q U : Interval} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ i < 16, (gridCandidate i Q U : ℝ)/(10^15 : ℝ) ≤ v)
    (hpos : 0 < gridBest Q U 0) : 1/(10^15 : ℝ) ≤ v :=
  one_unit_of_positive_integer_lower hpos
    (raiseCandidates_bound _ (by simpa only [Int.cast_zero,zero_div] using hv) hf)

theorem clampedRankin_one_of_positive_grid {Q U : Interval} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ i < 16, (gridCandidate i Q U : ℝ)/(10^15 : ℝ) ≤ v)
    (hpos : 0 < gridBest Q U 0) :
    (clampedRankin Q U 1 : ℝ)/(10^15 : ℝ) ≤ v := by
  have h1 := one_unit_of_positive_grid hv hf hpos
  exact clampedRankin_bound h1 (by simpa only [Int.cast_one] using h1) hf

theorem one_le_cutoff_of_inputs {q u W : ℝ} {U : Interval} (hq : 1 ≤ q)
    (hU : Contains (10^15) U u) (hUlo : 0 ≤ U.lo) (hW : q^u ≤ W) : 1 ≤ W := by
  have hu0 : 0 ≤ u := by
    have hl : (0 : ℝ) ≤ U.lo := by exact_mod_cast hUlo
    have hu := hU.1
    norm_num at hu
    nlinarith
  exact (Real.one_le_rpow hq hu0).trans hW

end RoundedBranch
end RankinSeries
end Goldbach
