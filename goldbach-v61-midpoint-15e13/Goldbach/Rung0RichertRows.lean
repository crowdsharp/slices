import Goldbach.Rung0RichertPrimeWindow

/-! The first 16 previously certified ratio blocks provide all 247 deletion
primes. Integer sums below are recomputed by the Lean kernel. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open FixedPoint Logarithm PrimeTable RichertTicks RankinSeries.CoefficientData

def deletionRows : List (ℕ × Interval) := (ratioPrefix 16).filter (fun t => decide (11 ≤ t.1))

theorem deletionRows_eq : deletionRows = deletionPrimes.map (fun p => (p,ratioKernel p)) := by
  rw [deletionRows,ratioPrefix_eq (by norm_num),List.filter_map]
  rfl

theorem deletionRows_keys : deletionRows.map Prod.fst = deletionPrimes := by
  simp [deletionRows_eq,List.map_map,Function.comp_def]

theorem deletionRows_sound {row : ℕ × Interval} (hr : row ∈ deletionRows) :
    0 < row.1 ∧ Contains scale row.2 (RankinSeries.Cutoff.ratio 20000 row.1) := by
  rw [deletionRows_eq] at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have h := mem_deletionPrimes.mp hp
  refine ⟨by omega,?_⟩
  rw [ratioKernel_eq (by omega) (by omega)]
  exact RankinSeries.Evaluation.primeRatio_sound h.2.2.pos

theorem deletionRows_sum (f : ℕ → ℝ) :
    (deletionRows.map (fun row => f row.1)).sum = ∑ p ∈ deletionSet, f p := by
  have h : deletionRows.map (fun row => f row.1) = deletionPrimes.map f := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun xs : List ℕ => xs.map f) deletionRows_keys
  rw [h]
  exact (List.sum_toFinset f deletionPrimes_nodup).symm

theorem tick_sum_upper (rows : List (ℕ × Interval)) (f : ℕ × Interval → ℝ)
    (g : ℕ × Interval → ℤ)
    (h : ∀ row ∈ rows, f row ≤ (g row : ℝ)/(scale : ℝ)) :
    (rows.map f).sum ≤ ((rows.map g).sum : ℤ)/(scale : ℝ) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    exact add_le_add (h row (by simp)) (ih (fun r hr => h r (by simp [hr])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deletionRows_count : deletionRows.length = 247 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem weight_sum_ticks : (deletionRows.map (fun row => weightTicks scale row.2.lo)).sum =
    38994128496167065 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_sum_ticks : (deletionRows.map (reciprocalTicks scale)).sum =
    445931862517871 := by decide +kernel

end Rung0
end LogGridDP
end Goldbach
