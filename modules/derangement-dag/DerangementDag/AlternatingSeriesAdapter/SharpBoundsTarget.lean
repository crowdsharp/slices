import DerangementDag.Specs
namespace DerangementDag.AlternatingSeriesAdapter
open DerangementDag.Specs
theorem alternating_series_ok : AlternatingSeriesFromFirstOrderAdapterSpec := by
  intro first step n
  induction n with
  | zero => simp [derangZ]
  | succ n ih =>
    have recurrence : (derangZ (n + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (derangZ n : ℝ) + (-1 : ℝ) ^ (n + 1) := by
      have h := first (n + 1) (Nat.succ_pos n)
      simpa only [Nat.add_sub_cancel, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow, Int.cast_neg, Int.cast_one] using
          congrArg (fun x : ℤ => (x : ℝ)) h
    rw [recurrence, ih, Finset.sum_range_succ (n := n + 1)]
    exact step n _
#print axioms alternating_series_ok
end DerangementDag.AlternatingSeriesAdapter
