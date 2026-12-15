import ChvatalSankoffLcsDag.Specs

open scoped Classical
open ChvatalSankoffLcsDag.Specs

namespace ChvatalSankoffLcsDag.LengthCeilingAndDiagonalLcsAdapter

private theorem lcs_le_length (xs ys : List Bool) :
    binLcsLen xs ys ≤ xs.length := by
  cases xs with
  | nil => simp [binLcsLen]
  | cons a xs =>
    cases ys with
    | nil => simp [binLcsLen]
    | cons b ys =>
      rw [binLcsLen]
      split
      · exact Nat.succ_le_succ (lcs_le_length xs ys)
      · exact max_le
          (Nat.le_succ_of_le (lcs_le_length xs (b :: ys)))
          (lcs_le_length (a :: xs) ys)
termination_by xs.length + ys.length

theorem bin_lcs_len_diag_ok : ChvatalSankoffLcsDag.Specs.LengthCeilingAndDiagonalLcsAdapterSpec := by
  refine ⟨lcs_le_length, ?_⟩
  intro xs
  induction xs with
  | nil => simp [binLcsLen]
  | cons a xs ih => simp [binLcsLen, ih]

end ChvatalSankoffLcsDag.LengthCeilingAndDiagonalLcsAdapter
