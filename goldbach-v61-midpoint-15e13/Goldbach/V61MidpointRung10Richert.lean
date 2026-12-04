import Goldbach.V61MidpointRung9Levels
import Goldbach.Rung10RichertBudget

/-! Separate Selberg levels for the two parts of the tenth Richert prime window. -/

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

open scoped BigOperators

namespace Goldbach.MidpointSift.Rung10Extended

open ArithmeticSupports FixedPoint SelbergCounting PrimeTable563k
open LogGridDP.Rung0 (scale tick_sum_upper)
open SourcePower.Rung10 SourcePower.Rung10.Budget
noncomputable section

private def smallRows : List (ℕ × Interval) :=
  (ratioPrefix 50).filter (fun row => decide (53 ≤ row.1))

private theorem block_key {row : ℕ × Interval} {b : ℕ} (hb : b < 5630)
    (hm : row ∈ ratioBlock b) : 100 * b ≤ row.1 ∧ row.1 < 100 * (b+1) := by
  rw [ratio_block_certificate _ hb] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  have h := (mem_sourceBlock hb).mp hp
  omega

private theorem ratioPrefix_filter_small {n : ℕ} (hn : n ≤ 5630) :
    (ratioPrefix n).filter (fun row => decide (row.1 < 5000)) = ratioPrefix (min n 50) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hN : n < 5630 := by omega
    simp only [ratioPrefix, List.filter_append]
    rw [ih (by omega)]
    by_cases h : n < 50
    · rw [min_eq_left (by omega : n ≤ 50), min_eq_left (by omega : n+1 ≤ 50), ratioPrefix]
      congr 1
      apply List.filter_eq_self.mpr
      intro row hr
      exact decide_eq_true ((block_key hN hr).2.trans_le (by omega))
    · rw [min_eq_right (by omega : 50 ≤ n), min_eq_right (by omega : 50 ≤ n+1)]
      have hnil : (ratioBlock n).filter (fun row => decide (row.1 < 5000)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro row hr
        simp only [decide_eq_true_eq]
        exact not_lt_of_ge ((show 5000 ≤ 100*n by omega).trans (block_key hN hr).1)
      rw [hnil, List.append_nil]

private theorem deletionRows_small :
    deletionRows.filter (fun row => decide (row.1 < 5000)) = smallRows := by
  unfold deletionRows smallRows
  rw [List.filter_comm, ratioPrefix_filter_small (by norm_num)]
  rfl

private theorem low_weight :
    (smallRows.map (fun row => weightTicks scale row.2.lo)).sum = 278663539015985800 := by
  decide +kernel

private theorem low_recip :
    (smallRows.map (reciprocalTicks scale)).sum = 402127582084436 := by
  decide +kernel

private theorem gated_sum {α β : Type} [AddMonoid β] (rows : List α)
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (rows.map (fun x => if p x then f x else 0)).sum =
      ((rows.filter (fun x => decide (p x))).map f).sum := by
  induction rows with
  | nil => rfl
  | cons q rows ih =>
    by_cases hp : p q <;> simp [hp, ih]

private theorem gated_complement {α β : Type} [AddCommMonoid β] (rows : List α)
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (rows.map (fun x => if p x then f x else 0)).sum +
      (rows.map (fun x => if p x then 0 else f x)).sum = (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons q rows ih =>
    by_cases hp : p q <;> simp [hp, add_assoc, ← ih, add_comm, add_left_comm]

private theorem small_tick_sum (f : ℕ × Interval → ℤ) :
    (deletionRows.map (fun row => if row.1 < 5000 then f row else 0)).sum =
      (smallRows.map f).sum := by
  rw [gated_sum, deletionRows_small]

private theorem gated_tick_le (f : ℕ → ℝ) (tick : ℕ × Interval → ℤ)
    (hf : ∀ row ∈ deletionRows, f row.1 ≤ (tick row : ℝ) / scale) :
    (∑ q ∈ deletionSet.filter (fun q => q < 5000), f q) ≤
        ((smallRows.map tick).sum : ℝ) / scale ∧
    (∑ q ∈ deletionSet.filter (fun q => ¬q < 5000), f q) ≤
        (((deletionRows.map tick).sum - (smallRows.map tick).sum : ℤ) : ℝ) / scale := by
  classical
  constructor
  · rw [Finset.sum_filter, ← deletionRows_sum, ← small_tick_sum]
    exact tick_sum_upper _ _ _ (by
      intro row hr
      by_cases h : row.1 < 5000
      · simpa [h] using hf row hr
      · simp [h])
  · have hcomp := gated_complement deletionRows (fun row => row.1 < 5000) tick
    rw [small_tick_sum] at hcomp
    have he :
        (deletionRows.map (fun row => if row.1 < 5000 then 0 else tick row)).sum =
          (deletionRows.map tick).sum - (smallRows.map tick).sum := by omega
    rw [Finset.sum_filter, ← deletionRows_sum, ← he]
    exact tick_sum_upper _ _ _ (by
      intro row hr
      by_cases h : row.1 < 5000
      · simp [h]
      · simpa [h] using hf row hr)

theorem weight_bounds :
    (∑ q ∈ deletionSet.filter (fun q => q < 5000), richertWeight sourceA q) ≤ (279 : ℝ) ∧
    (∑ q ∈ deletionSet.filter (fun q => ¬q < 5000), richertWeight sourceA q) ≤ (5501 : ℝ) := by
  have h := gated_tick_le (richertWeight sourceA) (fun row => weightTicks scale row.2.lo)
    (fun row hr =>
      let hs := deletionRows_sound hr
      row_weight_upper (by norm_num [scale]) sourceA_positive sourceA_le_log432000
        (by omega) hs.2)
  rw [low_weight, weight_sum_ticks] at h
  constructor
  · exact h.1.trans (by norm_num [scale])
  · exact h.2.trans (by norm_num [scale])

theorem reciprocal_bounds :
    (∑ q ∈ deletionSet.filter (fun q => q < 5000), richertWeight sourceA q / (q : ℝ)) ≤
        (402128/1000000 : ℝ) ∧
    (∑ q ∈ deletionSet.filter (fun q => ¬q < 5000), richertWeight sourceA q / (q : ℝ)) ≤
        (89046/1000000 : ℝ) := by
  have h := gated_tick_le (fun q => richertWeight sourceA q / q) (reciprocalTicks scale)
    (fun row hr =>
      let hs := deletionRows_sound hr
      row_reciprocal_upper (by norm_num [scale]) sourceA_positive sourceA_le_log432000 hs.1 hs.2)
  rw [low_recip, reciprocal_sum_ticks] at h
  constructor
  · exact h.1.trans (by norm_num [scale])
  · exact h.2.trans (by norm_num [scale])

end

end Goldbach.MidpointSift.Rung10Extended
